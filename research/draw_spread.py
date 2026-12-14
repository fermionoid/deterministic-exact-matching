"""Two vector figures for the bounded-increment matching draft."""
from draw_detour import arrow, sub
from draw_figures import GRAY, INK, OCHRE, TEAL, dot, label
from draw_group import PALE, TINT, caption
from draw_klein import new


def bypass():
    c = new("bypass", 204, "Four intersections and a walk avoiding the upper right cut")
    for y in (59, 148):
        arrow(c, (40, y), (481, y), GRAY, 1.45, .53)
    for x in (153, 367):
        arrow(c, (x, 185), (x, 19), GRAY, 1.45, .45)
    route = [(40, 148), (153, 148), (153, 59), (367, 59), (367, 19)]
    for a, b in zip(route, route[1:]):
        arrow(c, a, b, TEAL, 3.25, .53)
    for x, y, lab, num in [(17, 144, "P", "1"), (17, 55, "P", "2"),
                           (133, 186, "Q", "1"), (347, 186, "Q", "2")]:
        sub(c, x, y, lab, num)
    for i, y in enumerate((148, 59), 1):
        for j, x in enumerate((153, 367), 1):
            color = OCHRE if (i, j) == (1, 2) else TEAL
            dot(c, x, y, color, 5)
            label(c, x+13, y+7, "z", 17, color)
            label(c, x+22, y+5, f"{i}{j}", 10.5, color, "Times-Roman")
    dot(c, 40, 148, TEAL, 4.5)
    dot(c, 367, 19, TEAL, 4.5)
    caption(c, 76, 162, "start", 12, TEAL)
    caption(c, 394, 15, "end", 12, TEAL)
    caption(c, 434, 117, "first on row 1", 11.5, OCHRE)
    caption(c, 434, 102, "last on column 2", 11.5, OCHRE)
    caption(c, 260, 102, "outside samples", 12, TEAL)
    c.showPage()
    c.save()


def mass():
    c = new("charge", 126, "Charging ordered pairs along a shortest path")
    for x, tint in [(18, PALE), (354, TINT)]:
        c.setFillColor(tint)
        c.roundRect(x, 43, 148, 41, 9, stroke=0, fill=1)
    for i in range(12):
        x = 29+42*i
        col = TEAL if i < 4 else OCHRE if i >= 8 else INK
        if i < 11:
            arrow(c, (x, 64), (x+42, 64), INK, 1.25)
        dot(c, x, 64, col, 4.4)
    for x, t, color in [(92, "A", TEAL), (428, "B", OCHRE)]:
        label(c, x, 97, t, 17, color)
    caption(c, 260, 96, "middle", 12)
    for x, t, color in [(92, "prefix", TEAL), (428, "suffix", OCHRE)]:
        caption(c, x, 23, t, 12, color)
    c.showPage()
    c.save()


if __name__ == "__main__":
    bypass()
    mass()
