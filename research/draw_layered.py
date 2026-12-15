"""ReportLab vector diagrams for layered.tex."""
from math import cos, pi, sin

from draw_detour import arrow
from draw_figures import BORDER, GRAY, INK, OCHRE, TEAL, dot, label, white
from draw_group import caption
from draw_klein import new, path


def walks():
    c = new("layered-walks", 189, "Two repeated walks and one valid packing")
    for j, name in enumerate(("a", "b")):
        x = 73+124*j
        pts = [(x-37, 132), (x, 132), (x, 59), (x+37, 59)]
        for i, (u, v) in enumerate(zip(pts, pts[1:])):
            arrow(c, u, v, OCHRE if i == 1 else TEAL, 2.4)
        for u, v in pts:
            dot(c, u, v)
        for yy, level in ((132, 0), (59, 1)):
            label(c, x-20, yy+11, f"{name}, {level}", 12)
        label(c, x-39, 114, f"s{j+1}", 12)
        label(c, x+39, 41, f"t{j+1}", 12)
    path(c, [(259, 28), (259, 157)], BORDER, 1)
    for x, y in ((389, 125), (389, 61)):
        if y == 125:
            arrow(c, (x-82, y), (x, y), TEAL, 2.6)
            arrow(c, (x, y), (x+82, y), TEAL, 2.6)
            for i, title in enumerate(("s1", "a", "t1")):
                dot(c, x+82*(i-1), y)
                label(c, x+82*(i-1), y+12, title, 14)
        else:
            c.setStrokeColor(OCHRE)
            c.setLineWidth(2.5)
            c.circle(x, y+15, 15, stroke=1, fill=0)
            arrow(c, (x+14.9, y+17), (x+14.7, y+12), OCHRE, 2.2)
            dot(c, x, y)
            label(c, x, y-18, "b", 14)
    caption(c, 129, 9, "Two paths in the layers", 12)
    caption(c, 389, 9, "A path and a loop after projection", 12)
    c.showPage()
    c.save()


def ring():
    n = 9
    c = new("layered-ring", 187, "One winding on an odd number of vertices")
    for j, steps in enumerate(((2,)*9, (1, 1, 2, 1, 2, 2))):
        pts = [(129+262*j+77*sin(2*pi*i/n), 101+72*cos(2*pi*i/n)) for i in range(n)]
        v, active = 0, set()
        for step in steps:
            u = (v+step) % n
            col = OCHRE if step == 1 else TEAL
            a, b = pts[v], pts[u]
            path(c, [a, b], white, 5.8)
            arrow(c, a, b, col, 2.2, .51)
            active.add(v)
            v = u
        assert v == 0
        for i, (x, y) in enumerate(pts):
            dot(c, x, y, INK if i in active else GRAY, 8)
            label(c, x, y-3.5, str(i), 10, white, "Helvetica")
    caption(c, 129, 5, "Total advance 18, no red arcs", 12)
    caption(c, 391, 5, "Total advance 9, three red arcs", 12)
    c.showPage()
    c.save()


if __name__ == "__main__":
    walks()
    ring()
