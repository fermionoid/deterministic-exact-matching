"""Vector illustrations for unbounded.tex. Run in its directory with ReportLab."""
from math import pi, cos, sin
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white

INK = HexColor("#152f42")
TEAL = HexColor("#006F68")
OCHRE = HexColor("#AD4324")
GRAY = HexColor("#A7B8C4")
BORDER = HexColor("#D0DCE1")
OUT = Path("tmp/pdfs")
OUT.mkdir(exist_ok=True, parents=True)


def label(c, x, y, s, size=11, color=INK, font="Times-Italic"):
    c.setFillColor(color)
    c.setFont(font, size)
    c.drawCentredString(x, y, s)


def dot(c, x, y, color=INK, r=3.2):
    c.setFillColor(white)
    c.circle(x, y, r + 1.6, stroke=0, fill=1)
    c.setFillColor(color)
    c.circle(x, y, r, stroke=0, fill=1)


def graph(c, shift, sign, accent):
    c.saveState()
    c.translate(shift, 0)
    A = [(28 + i * 48, 131) for i in range(5)]
    B = [(x, 86) for x, _ in A]
    X, Y = (66, 24), (182, 24)
    c.setStrokeColor(GRAY)
    c.setLineWidth(1.0)
    c.setLineCap(1)
    c.bezier(*A[0], -1, 183, 249, 183, *A[-1])
    for i in range(5):
        c.line(*B[i], *A[i])
        c.line(*B[i], *X)
        c.line(*B[i], *Y)
        if i < 4:
            c.line(*A[i], *A[i+1])
    for u, v in [(A[1], A[2]), (X, B[1 if sign == 1 else 2]),
                 (Y, B[2 if sign == 1 else 1])] + [(A[i], B[i]) for i in (0, 3, 4)]:
        c.setStrokeColor(white)
        c.setLineWidth(6)
        c.line(*u, *v)
        c.setStrokeColor(accent)
        c.setLineWidth(3.1)
        c.line(*u, *v)
    for i in range(5):
        for tag, (x, y) in (("a", A[i]), ("b", B[i])):
            dot(c, x, y, accent)
            y_label = y + (8 if tag == "a" else 6)
            x += 11 if tag == "b" or i == 0 else (-11 if i == 4 else 0)
            label(c, x-2, y_label, tag, 12)
            label(c, x+3.5, y_label-2, str(i), 8, font="Times-Roman")
    for tag, (x, y) in (("x", X), ("y", Y)):
        dot(c, x, y, accent)
        label(c, x, y-14, tag, 13)
    c.restoreState()


def draw_core():
    c = Canvas(str(OUT / "oriented-cycle.pdf"), pagesize=(510, 181), invariant=1)
    c.setTitle("Two orientations of a core matching")
    graph(c, 1, 1, TEAL)
    graph(c, 261, -1, OCHRE)
    c.setStrokeColor(BORDER)
    c.setLineWidth(0.65)
    c.line(255, 13, 255, 167)
    c.showPage()
    c.save()


def draw_ports():
    c = Canvas(str(OUT / "odd-cluster.pdf"), pagesize=(510, 139), invariant=1)
    c.setTitle("Replacing a vertex with a five-port cluster")
    c.setLineCap(1)
    for offset, matching in ((98, False), (361, True)):
        points = [(offset + 45*cos(pi/2 + 2*pi*j/5), 69 + 45*sin(pi/2 + 2*pi*j/5))
                  for j in range(5)]
        ends = [(offset + dx, 69 + dy) for dx, dy in
                ((0, 65), (-84, 29), (-49, -59), (49, -59), (84, 29))]
        for j, p in enumerate(points):
            c.setStrokeColor(GRAY)
            c.setLineWidth(1.15)
            if matching:
                for q in points[j+1:]:
                    c.line(*p, *q)
            else:
                c.line(offset, 69, *p)
            c.line(*p, *ends[j])
        if matching:
            c.setStrokeColor(TEAL)
            c.setLineWidth(2.9)
            c.line(*points[0], *ends[0])
            for j in (1, 2):
                c.line(*points[j], *points[-j])
            for j, p in enumerate(points):
                dot(c, *p, TEAL)
                x, y = p
                label(c, x+(10 if j in (0, 3, 4) else -10), y-(11 if j in (1, 4) else 3),
                      str(j), 10, font="Helvetica")
        else:
            dot(c, offset, 69, INK)
            label(c, offset+11, 58, "a", 13)
            label(c, offset+16, 55, "i", 9)
    c.setLineWidth(1.2)
    c.setStrokeColor(INK)
    c.line(207, 69, 249, 69)
    c.line(244, 73, 249, 69)
    c.line(244, 65, 249, 69)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw_core()
    draw_ports()
