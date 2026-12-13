"""Vector diagram for mod3.tex. Run in its directory with ReportLab."""
from math import hypot
from draw_figures import Canvas, GRAY, INK, OCHRE, OUT, TEAL, dot, label


def arrow(c, p, q, color, width, at=.58, dashed=False):
    x, y = p
    X, Y = q
    c.saveState()
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.setLineCap(1)
    if dashed:
        c.setDash(4, 4)
    c.line(x, y, X, Y)
    c.setDash()
    px, py = x+(X-x)*at, y+(Y-y)*at
    h = hypot(X-x, Y-y)
    dx, dy = (X-x)/h, (Y-y)/h
    for k in [-1, 1]:
        c.line(px, py, px-5*dx+k*3*dy, py-5*dy-k*3*dx)
    c.restoreState()


def sub(c, x, y, s, subscript):
    label(c, x-2, y, s, 14)
    label(c, x+5, y-3, subscript, 10)


def main():
    c = Canvas(str(OUT / "hybrid.pdf"), pagesize=(520, 156), invariant=1)
    c.setTitle("A row change followed by a column change")
    U, V, u, v = (32, 123), (488, 123), (32, 37), (488, 37)
    A, B, x, y = (116, 123), (404, 123), (194, 37), (326, 37)
    arrow(c, A, B, GRAY, 1.3, .50, True)
    arrow(c, u, x, GRAY, 1.5)
    arrow(c, y, v, GRAY, 1.5)
    arrow(c, U, A, TEAL, 2.9)
    arrow(c, A, x, OCHRE, 2.9)
    arrow(c, x, y, TEAL, 2.9)
    arrow(c, y, B, OCHRE, 2.9)
    arrow(c, B, V, TEAL, 2.9)
    for pt in (U, V, u, v, A, B, x, y):
        dot(c, *pt, INK if pt in (u, v) else TEAL, 4)
    for pt, lab, index in [(U, "u", "k"), (V, "v", "l"), (u, "u", "i"), (v, "v", "j")]:
        sub(c, pt[0]+(17 if pt[0] > 260 else -17), pt[1]-4, lab, index)
    sub(c, 260, 133, "P", "kl")
    sub(c, 260, 13, "P", "ij")
    for p, t in [(A, "A"), (B, "B")]:
        label(c, p[0], p[1]+11, t, 14)
    for p, t in [(x, "s"), (y, "t")]:
        label(c, p[0], p[1]-17, t, 15)
    for a, t in [(102, "change row"), (423, "change column")]:
        label(c, a, 73, t, 11, OCHRE, "Helvetica")
    label(c, 260, 54, "t    s", 14, TEAL)
    c.setLineWidth(1)
    c.setStrokeColor(TEAL)
    c.line(255, 57, 263, 57)
    c.showPage()
    c.save()


if __name__ == "__main__":
    main()
