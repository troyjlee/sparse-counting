"""Regenerate the vector diagram used in the paper with ReportLab."""
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

out = Path(__file__).with_name("split.pdf")
ink, teal, rust = "#153146", "#00645F", "#98471B"
c = Canvas(str(out), pagesize=(468, 105), invariant=1)
c.setTitle("Exact recovery from high parts and promoted remainders")


def label(x, y, text, color=ink, size=10, face="Helvetica"):
    c.setFont(face, size)
    c.setFillColor(HexColor(color))
    c.drawCentredString(x, y, text)


def path(coords, color):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(0.9)
    p = c.beginPath()
    p.moveTo(*coords[0])
    for xy in coords[1:]:
        p.lineTo(*xy)
    c.drawPath(p)
    x, y = coords[-1]
    c.line(x-4, y+2, x, y)
    c.line(x-4, y-2, x, y)


c.setFillColor(HexColor("#F3F6F7"))
c.roundRect(0, 0, 468, 105, 5, stroke=0, fill=1)
label(49, 63, "BLOCK TOTALS", size=8, face="Helvetica-Bold")
label(49, 40, "8,  5,  2", size=15, face="Times-Roman")
for y, col in [(76, teal), (28, rust)]:
    path([(86, 52), (98, 52), (98, y), (117, y)], col)
    path([(223, y), (245, y)], col)
    path([(329, y), (346, y), (346, 52), (362, 52)], col)
label(170, 83, "MULTIPLES OF 3", teal, 8, "Helvetica-Bold")
label(170, 65, "6 + 3 + 0", size=14, face="Times-Roman")
label(170, 35, "REMAINDERS", rust, 8, "Helvetica-Bold")
label(170, 17, "2 + 2 + 2", size=14, face="Times-Roman")
label(287, 72, "H = 9", teal, 14, "Times-Bold")
label(287, 24, "L = 3 × 6", rust, 14, "Times-Bold")
label(412, 63, "RECOVER", size=8, face="Helvetica-Bold")
label(412, 40, "9 + 18/3 = 15", size=14, face="Times-Roman")
c.showPage()
c.save()
