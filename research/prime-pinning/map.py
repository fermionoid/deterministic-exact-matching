"""Build the vector proof guide for the first page with ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path

out = Path(__file__).with_name("proof-map.pdf")
c = Canvas(str(out), pagesize=(462, 98), invariant=True)
c.setTitle("Dependencies in the prime pinning proof")
ink, teal, grey = map(HexColor, ("#152F42", "#006F68", "#526873"))
line = HexColor("#A3BAC0")
for y in (90, 6):
    c.setStrokeColor(line)
    c.setLineWidth(0.5)
    c.line(0, y, 462, y)
for x, label, title, copy in [
    (0, "01   /   ARRAYS", "A common rank test",
     ("A missing residue controls", "the first variation of a", "small observed submatrix.")),
    (159, "02   /   GRAPHS", "Two outcomes",
     ("A compression yields odd sets.", "A low-rank derivative gives", "local edge equations.")),
    (318, "03   /   PINNING", "The contradiction",
     ("Bipartite exit choices handle", "the first case. A surviving", "cycle handles the second.")),
]:
    c.setFont("Helvetica-Bold", 7.8)
    c.setFillColor(teal)
    c.drawString(x, 73, label)
    c.setFillColor(ink)
    c.setFont("Times-Bold", 12)
    c.drawString(x, 56.5, title)
    c.setFillColor(grey)
    c.setFont("Helvetica", 8.8)
    for j, text in enumerate(copy):
        assert c.stringWidth(text, "Helvetica", 8.8) < 143
        c.drawString(x, 41.5 - 11.6 * j, text)
c.save()
