"""Vector diagrams for the proof in solid.tex. Run here with ReportLab."""
from math import cos, pi, sin

from draw_figures import BORDER, GRAY, INK, OCHRE, TEAL, dot, label, white
from draw_group import caption
from draw_klein import new, path


def permutations():
    c = new("solid-triples", 133, "The unique dependence on K3,3")
    for i, p in enumerate(("123", "231", "312", "132", "213", "321")):
        x = 39 + i*83 + (27 if i > 2 else 0)
        color = TEAL if i < 3 else OCHRE
        for j, s in enumerate(p):
            path(c, [(x-25, 106-30*j), (x+25, 136-30*int(s))], color, 2.6)
        for j in range(3):
            for dx in (-25, 25):
                dot(c, x+dx, 106-30*j, INK, 3.6)
        caption(c, x, 20, p, 12, color)
    label(c, 260, 69, "=", 21, INK, "Times-Roman")
    c.showPage()
    c.save()


def chords():
    c = new("solid-chords", 181, "Three forbidden chord arrangements")
    for j, cx in enumerate((86, 260, 434)):
        def point(i, radius=58):
            a = pi/2-i*pi/6
            return cx + radius*cos(a), 104 + radius*sin(a)

        def trace(steps, col, width=2.8):
            path(c, [point(k) for k in steps], col, width)

        trace(range(13), GRAY, 1.45)
        if j == 0:
            trace((0, 5), OCHRE)
            for i in (1, 3, 6, 8, 10):
                trace((i, i+1), TEAL)
        elif j == 1:
            trace((0, 6), OCHRE)
            trace((3, 9), white, 5.2)
            trace((3, 9), OCHRE)
            for i in (1, 4, 7, 10):
                trace((i, i+1), TEAL)
        else:
            trace((0, 1, 2, 3, 4, 0), OCHRE)
            trace((7, 8, 9, 10, 11, 7), OCHRE)
            trace((5, 6), TEAL)
        for i in range(12):
            dot(c, *point(i), INK if i % 2 else TEAL, 3.8)
        caption(c, cx, 11, ("One usable chord", "Two usable chords",
                            "Two disjoint odd cycles")[j], 12)
    c.showPage()
    c.save()


def pentagons():
    c = new("solid-pentagons", 172, "The two remaining ten-vertex graphs")
    for side, (z, a, b) in enumerate((
        ((1, 3), (0, 1, 2, 6, 7), (4, 3, 8, 9, 5)),
        ((1, 5), (0, 1, 2, 3, 4), (7, 9, 8, 5, 6))
    )):
        def edges(cycle):
            return {tuple(sorted((a, b))) for a, b in zip(cycle, cycle[1:]+cycle[:1])}

        graph = edges(tuple(range(8))) | {(0, 4), (2, 6), (8, 9)}
        graph.update((i, 8 if i in z else 9) for i in (1, 3, 5, 7))
        assert edges(a) | edges(b) <= graph
        xy = {}
        for j, seq in enumerate((a, b)):
            for i, v in enumerate(seq):
                angle = -i*2*pi/5
                xy[v] = (260*side+130+(2*j-1)*(66-46*cos(angle)),
                         91+46*sin(angle))
        for u, v in sorted(graph - edges(a) - edges(b)):
            path(c, [xy[u], xy[v]], GRAY, 1.15)
        for seq, color in ((a, TEAL), (b, OCHRE)):
            path(c, [xy[t] for t in seq + seq[:1]], color, 2.8)
            for v in seq:
                x, y = xy[v]
                dot(c, x, y, color, 8.3)
                label(c, x, y-3.7, str(v), 10.5, white, "Helvetica")
        caption(c, 260*side+130, 10, f"8 is adjacent to {z[0]}, {z[1]} and 9", 12)
    path(c, [(260, 28), (260, 157)], BORDER, 0.75)
    c.showPage()
    c.save()


if __name__ == "__main__":
    permutations()
    chords()
    pentagons()
