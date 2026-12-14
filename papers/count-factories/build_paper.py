"""Typeset the body with Tectonic and assemble the working paper with ReportLab."""
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import tempfile

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
out = HERE / "count-factories.pdf"
cache = HERE / ".cache" / "count-factories"
cache.mkdir(parents=True, exist_ok=True)


def diagram(path):
    c = Canvas(str(path), pagesize=(468, 78), invariant=1)
    for x, w, name, desc in [(0, 133, "COUNT SETS", "Disjoint simple pieces"),
                              (165, 138, "BLOCKS", "Integer word counts"),
                              (335, 133, "SAMPLER", "Label or retry")]:
        c.setFillColor(HexColor("#edf5f4"))
        c.roundRect(x, 16, w, 51, 4, fill=1, stroke=0)
        c.setFillColor(HexColor("#096056"))
        c.setFont("Helvetica-Bold", 9)
        c.drawCentredString(x+w/2, 46, name)
        c.setFillColor(HexColor("#183042"))
        c.setFont("Helvetica", 10)
        c.drawCentredString(x+w/2, 30, desc)
    c.setStrokeColor(HexColor("#09796e"))
    c.setLineWidth(1.2)
    for x in (139, 309):
        c.line(x, 42, x+19, 42)
        c.line(x+15, 46, x+19, 42)
        c.line(x+15, 38, x+19, 42)
    c.showPage()
    c.save()


def frame(n, total):
    data = BytesIO()
    c = Canvas(data, pagesize=(612, 792), invariant=1)
    c.setStrokeColor(HexColor("#bdd2d1"))
    c.setLineWidth(.65)
    c.line(72, 733, 540, 733)
    c.line(72, 56, 540, 56)
    c.setFillColor(HexColor("#096056"))
    c.setFont("Helvetica-Bold", 8.5)
    c.drawString(72, 744, "EXACT SAMPLING    /    GEOMETRIC COUNTS")
    c.drawRightString(540, 744, "WORKING PAPER")
    c.setFillColor(HexColor("#41576a"))
    c.setFont("Helvetica", 9)
    c.drawString(72, 39, "13 December 2026    /    Independent review pending")
    c.drawRightString(540, 39, f"{n}   /   {total}")
    c.showPage()
    c.save()
    data.seek(0)
    return PdfReader(data).pages[0]


with tempfile.TemporaryDirectory(dir=cache) as work:
    wd = Path(work)
    diagram(wd / "flow.pdf")
    shutil.copyfile(HERE / "main.tex", wd / "main.tex")
    subprocess.run(["tectonic", "--only-cached", "--keep-logs", "main.tex"], cwd=wd, check=True)
    shutil.copyfile(wd / "main.log", cache / "paper.log")
    pdf = PdfReader(wd / "main.pdf")
    writer = PdfWriter(clone_from=pdf)
    for i, page in enumerate(writer.pages, start=1):
        page.merge_page(frame(i, len(writer.pages)))
    writer.add_metadata({"/Title": "Finite-state sampling of geometric count tests",
                         "/Subject": "Semilinear partitions, block simulation and pushdown machines"})
    with out.open("wb") as stream:
        writer.write(stream)
    print(out, len(pdf.pages), "pages")
