"""Vector illustrations for bvn3.tex. Run in this directory with ReportLab."""
from math import cos, pi, sin

from draw_figures import BORDER, GRAY, INK, OCHRE, TEAL, dot, label, white
from draw_group import caption, PALE
from draw_klein import new, path


def cores():
    c = new("bvn3-cores", 184, "Six deleted vertices in the two signed cores")
    for panel in range(2):
        x = 261*panel+128
        rows = [(x+65*j, 137) for j in (-1, 0, 1)]
        cols = [(x+90*j, 40) for j in (-1, 0, 1)]
        triangle = [(x-85, 128), (x-42, 128), (x-64, 167)]
        if panel:
            path(c, triangle+triangle[:1], INK, 1.4)
        for i, u in enumerate(rows):
            for j, v in enumerate(cols):
                a = triangle[j] if panel and not i else u
                path(c, [a, v], GRAY, 1.1)
        for i, u in enumerate(rows):
            j = (i+1) % 3
            a = triangle[j] if panel and not i else u
            path(c, [a, cols[j]], white, 5)
            path(c, [a, cols[j]], TEAL, 2.7)
        for p in (rows[1:]+triangle[:1] if panel else rows)+cols:
            dot(c, *p, OCHRE, 5.6)
        if panel:
            for a in triangle[1:]:
                dot(c, *a, INK, 5.6)
            for j, (x0, y) in enumerate(triangle):
                label(c, x0+(-16, -7, 15)[j], y+(3, -18, 3)[j], "t"+str(j), 12)
        caption(c, x, 10, "Triangle expansion" if panel else "Ordinary core", 12)
    path(c, [(259, 27), (259, 161)], BORDER, .85)
    c.showPage()
    c.save()


def ports():
    c = new("bvn3-ports", 142, "Four single traversals of one cell")
    for j in range(4):
        x = 66+129*j
        y = 79
        c.setFillColor(PALE)
        c.roundRect(x-32, y-18, 64, 36, 8, fill=1, stroke=0)
        a, b = (x-17, y), (x+17, y)
        left = [(x-54, y+41), (x-54, y-41)]
        right = [(x+54, y+41), (x+54, y-41)]
        for pt in left:
            path(c, [pt, a], GRAY, 1.5)
        for pt in right:
            path(c, [b, pt], GRAY, 1.5)
        path(c, [a, b], GRAY, 1.6)
        path(c, [left[j//2], a], TEAL, 3.4)
        path(c, [b, right[j % 2]], TEAL, 3.4)
        for pt in (*left, *right):
            dot(c, *pt, INK)
        for (i, k), s in zip((a, b), "HT"):
            dot(c, i, k, INK, 9)
            label(c, i, k-3.8, s, 11, white, "Helvetica")
        caption(c, x, 11, ("base / base", "base / extra", "extra / base", "extra / extra")[j], 12)
    c.showPage()
    c.save()


def heptagons():
    # The exceptional j=1 case with two source ports in the same cell.
    A, B = (0, 5, 9, 11, 6, 1, 2), (3, 8, 12, 13, 10, 4, 7)
    bridges = [(0, 12), (5, 4), (9, 8), (11, 10), (6, 3), (1, 13), (2, 7)]
    assert sorted(i for edge in bridges for i in edge) == list(range(14))
    c = new("bvn3-heptagons", 188, "Two odd cycles in a fourteen-vertex exception")
    spot = {}
    for j, group in enumerate((A, B)):
        for k, v in enumerate(group):
            theta = (k-2.5)*pi*2/7
            spot[v] = 260+(1-2*j)*(75*cos(theta)-136), 94+75*sin(theta)
    for a, b in bridges:
        path(c, [spot[a], spot[b]], GRAY, 1.14)
    for group, col in ((A, TEAL), (B, OCHRE)):
        path(c, [spot[v] for v in group+group[:1]], white, 6.4)
        path(c, [spot[v] for v in group+group[:1]], col, 3.2)
        for v in group:
            x, y = spot[v]
            dot(c, x, y, col, 10.3)
            label(c, x, y-3.6, str(v), 11, white, "Helvetica")
    c.showPage()
    c.save()


def split():
    c = new("bvn3-split", 138, "Splitting a surviving triangle vertex")
    for j, (a, b) in enumerate(((115, 115), (327, 459))):
        for k, delta in enumerate((-41, 41)):
            path(c, [(a-47, 74+delta), (a, 74)], TEAL, 2.4)
            path(c, [(b, 74), (b+47, 74+delta)], GRAY, 2)
            dot(c, a-47, 74+delta, TEAL)
            dot(c, b+47, 74+delta, INK)
        if j:
            path(c, [(a, 74), (b, 74)], INK, 1.8)
            for x, name in zip((a, (a+b)/2, b), ("c", "H", "T")):
                dot(c, x, 74, INK, 5.7)
                label(c, x, 87, name, 15)
            label(c, a+33, 52, "1 - a", 14)
            label(c, b-33, 52, "a", 14)
        else:
            dot(c, a, 74, INK, 5.7)
            label(c, a, 88, "t", 15)
    caption(c, 115, 6, "Original vertex", 12)
    caption(c, 393, 6, "Zero-cost expansion", 12)
    path(c, [(203, 74), (248, 74)], OCHRE, 2, 0)
    c.showPage()
    c.save()


if __name__ == "__main__":
    cores()
    ports()
    heptagons()
    split()
