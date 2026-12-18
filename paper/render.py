"""Build the paper. Run with Python 3.11+, Pandoc 3 and a full TeX Live."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json, re, subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
meta = json.loads((root.parent / "metadata/results.json").read_text())
title = meta["title"]
source = (root / "paper.md").read_text().strip()
assert source.startswith("# " + title)
source = source.replace("**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0\n", "", 1)
def tex(text):
    return subprocess.check_output(
        ["pandoc", "-f", "markdown+tex_math_dollars-smart-implicit_figures",
         "-t", "latex", "--wrap=none"], input=text, text=True).strip()

def typeset(md):
    blocks = []
    for para in md.strip().split("\n\n"):
        if para.startswith("## ") and not para.startswith("## 1. "):
            blocks.append(r"\clearpage" + "\n" + tex(para))
        elif para.startswith("| "):
            rows = [row.strip().strip('|').split(" | ") for row in para.splitlines()]
            n = len(rows[0])
            assert all(len(row)==n for row in rows if row is not rows[1])
            spec = 'l' + 'c'*(n-2) + r'>{\raggedright\arraybackslash}X'
            blocks.append(r"\begin{center}\small\begin{tabularx}{\linewidth}{@{}"+spec+r"@{}}\toprule")
            for i,row in enumerate(rows):
                if i == 1:
                    blocks.append(r"\midrule")
                    continue
                cells = [tex(cell.strip()) for cell in row]
                if i == 0:
                    cells = [r"\textbf{"+cell+"}" for cell in cells]
                blocks.append(" & ".join(cells)+r" \\")
            blocks.append(r"\bottomrule\end{tabularx}\end{center}")
        elif para.startswith("**Example.**"):
            blocks.append(r"""\begin{center}
\begin{tikzpicture}[x=1.11cm,y=1cm,>=stealth,
letter/.style={font=\small\sffamily,text=ink},
item/.style={draw=ink!60,rounded corners=1.7pt,minimum width=9mm,minimum height=5mm,inner sep=1pt}]
\node[letter,anchor=east] at (-.65,0) {Demand copy $i$};
\node[letter,anchor=east] at (-.65,-.82) {Read $j$};
\foreach \j in {0,...,4}{
  \pgfmathtruncatemacro{\i}{4-\j}
  \ifnum\j<3
    \node[item] (t\j) at (\j,0) {$\i$};
    \node[item,fill=accent!15] (b\j) at (\j,-.82) {$\j$};
  \else
    \node[item,fill=ink!15] (t\j) at (\j,0) {$\i$};
    \node[item] (b\j) at (\j,-.82) {$\j$};
  \fi
  \draw[->,thin,ink] (b\j) -- (t\j);
}
\draw[accent,thick] (-.42,-1.17) -- (2.42,-1.17);
\draw[ink,thick] (2.58,-1.17) -- (4.42,-1.17);
\node[letter,text=accent,font=\footnotesize\sffamily] at (1,-1.39) {Relay record};
\node[letter,font=\footnotesize\sffamily] at (3.5,-1.39) {Source record};
\end{tikzpicture}
\end{center}""")
            blocks.append(tex(para))
        elif para.startswith("### Sources"):
            blocks.append(tex(para) + r"\small")
        elif para.startswith("**AI disclosure.**"):
            blocks.append(r"\begin{disclosure}"+tex(para)+r"\end{disclosure}")
        elif para.startswith("**Abstract.**"):
            blocks.append(r"\begin{abstracttext}"+tex(para)+r"\end{abstracttext}")
        else:
            blocks.append(tex(para))
    return "\n\n".join(blocks)
preamble = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[margin=1.08in,top=1.06in,bottom=1.09in]{geometry}
\usepackage{amsmath,amssymb,mathpazo,booktabs,array,tabularx,tikz}
\usepackage[scaled=0.92]{helvet}
\usepackage{microtype,xcolor,titlesec,enumitem,hyperref}
\definecolor{ink}{HTML}{172C41}
\definecolor{accent}{HTML}{05665F}
\hypersetup{colorlinks=true,urlcolor=accent,linkcolor=ink,pdfauthor={Joshua Nunley}}
\titleformat{\section}{\color{ink}\sffamily\bfseries\Large}{}{0pt}{}
\titleformat{\subsection}{\color{accent}\sffamily\bfseries\large}{}{0pt}{}
\titlespacing*{\section}{0pt}{14pt plus 2pt}{4pt}
\titlespacing*{\subsection}{0pt}{8pt plus 2pt}{3pt}
\setlist{leftmargin=1.6em,topsep=2pt,itemsep=1pt}
\setlength{\parskip}{5pt plus 1pt minus 1pt}
\setlength{\parindent}{0pt}
\setlength{\emergencystretch}{2.5em}
\renewcommand{\arraystretch}{1.15}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{1pt}}
\newenvironment{disclosure}{\par\begingroup\color{accent}\footnotesize\sffamily}{\par\endgroup}
\newenvironment{abstracttext}{\par\begingroup\color{ink}\normalsize}{\par\endgroup}
\setcounter{secnumdepth}{0}
\pagestyle{empty}\raggedbottom
\widowpenalty=9400\clubpenalty=9400
\begin{document}
{\raggedright\sffamily\bfseries\fontsize{25}{28}\selectfont\color{ink} TITLEHERE\par}
\vspace{3pt}
{\large Joshua Nunley}\quad{\small\color{accent}\sffamily 18 December 2026\quad / \quad v0.1.0}
\par\vspace{4pt}\hrule height .55pt\vspace{4pt}
"""
with TemporaryDirectory() as out:
    folder = Path(out)
    script = preamble.replace("Joshua Nunley",meta["author"]).replace("TITLEHERE",tex(title)) + typeset(source.split("\n",1)[1]) + "\n\\end{document}\n"
    (folder / "paper.tex").write_text(script)
    for _ in range(2):
        proc = subprocess.run(["pdflatex","-halt-on-error","-interaction=nonstopmode","paper.tex"],
                              cwd=out,text=True,stdout=subprocess.PIPE)
        if proc.returncode:
            print(proc.stdout[-1500:])
            raise SystemExit(proc.returncode)
    for msg in re.findall(r"Overfull[^\n]*\n[^\n]*", proc.stdout):
        print(msg)
    orig = PdfReader(folder / "paper.pdf")
    result = PdfWriter(clone_from=orig)
    result.add_metadata({"/Title": title, "/Author":meta["author"],
                         "/Subject":meta["summary"], "/Keywords":", ".join(meta["keywords"])})
    for page_num, page in enumerate(result.pages,1):
        w,h = float(page.mediabox.width), float(page.mediabox.height)
        stream = BytesIO()
        c = Canvas(stream, pagesize=(w,h), invariant=1)
        c.setFillColor(HexColor("#05665F"))
        c.rect(78,h-50,16,3,fill=1,stroke=0)
        c.setFont("Helvetica-Bold",8.1)
        c.drawString(102,h-51,meta["field"].upper())
        c.setFillColor(HexColor("#364D62"))
        c.setFont("Helvetica",8.1)
        c.drawRightString(w-78,h-51,"RESEARCH PREPRINT     /     AI DISCLOSURE ON PAGE 1")
        c.setStrokeColor(HexColor("#C4D1D5"))
        c.setLineWidth(.5)
        c.line(78,59,w-78,59)
        c.drawString(78,43,meta["short_title"])
        c.drawRightString(w-78,43,f"{page_num}    /    {len(result.pages)}")
        c.save()
        page.merge_page(PdfReader(stream).pages[0])
    result.write(root / "paper.pdf")
    print(title, len(result.pages), "pages")
    assert "AI disclosure" in PdfReader(root / "paper.pdf").pages[0].extract_text()
