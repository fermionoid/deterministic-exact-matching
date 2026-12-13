"""Vector diagrams for the two-parity draft. Run in this directory with ReportLab."""
from draw_figures import Canvas, GRAY, INK, OCHRE, OUT, TEAL, dot, label, white
from draw_detour import arrow, sub


def new(name, h, title):
    c = Canvas(str(OUT / (name + ".pdf")), pagesize=(520, h), invariant=1)
    c.setTitle(title)
    return c


def path(c, pts, color=TEAL, width=2.2, head=None):
    c.saveState()
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.setLineJoin(1)
    c.setLineCap(1)
    c.lines([(x, y, a, b) for (x, y), (a, b) in zip(pts, pts[1:])])
    if head is not None:
        arrow(c, pts[head], pts[head+1], color, width)
    c.restoreState()


def closure():
    c = new("closure", 161, "Closing a path through a strong component")
    c.setStrokeColor(GRAY)
    c.setDash(4, 3)
    c.setLineWidth(1.2)
    c.roundRect(169, 64, 183, 84, 15, stroke=1, fill=0)
    c.setDash()
    label(c, 190, 128, "U", 15)
    for x, index in ((51, "i"), (260, "j"), (469, "k")):
        y = 98
        path(c, [(x-30, y), (x-14, y+22), (x+14, y+22), (x+30, y),
                 (x+14, y-22), (x-14, y-22), (x-30, y)], INK, 1.65, 1)
        sub(c, x, y-4, "C", index)
    for x, y, t in ((123, 98, "u"), (395, 98, "v")):
        label(c, x, y+12, t, 14, TEAL)
    path(c, [(81, 98), (186, 98)], TEAL, 2.6, 0)
    path(c, [(186, 98), (211, 98), (230, 98)], OCHRE, 2.4, 0)
    path(c, [(290, 98), (335, 98)], OCHRE, 2.4, 0)
    path(c, [(335, 98), (439, 98)], TEAL, 2.6, 0)
    path(c, [(455, 76), (455, 36), (65, 36), (65, 76)], INK, 1.8, 1)
    label(c, 260, 14, "R", 15)
    for x, y in [(81, 98), (186, 98), (230, 98), (290, 98), (335, 98),
                 (439, 98), (455, 76), (65, 76)]:
        dot(c, x, y)
    c.showPage()
    c.save()


def diamonds():
    c = new("diamonds", 172, "Two independent choices on one directed cycle")
    for x, sym in [(25, "Q"), (218, "R")]:
        for k, shift in enumerate([27, -27]):
            color = (TEAL, OCHRE)[k]
            path(c, [(x, 95), (x+26, 95+shift), (x+94, 95+shift),
                     (x+120, 95)], color, 2.3, 1)
            sub(c, x+60, 95+(39 if not k else -45), sym, str(k))
    arrow(c, (145, 95), (218, 95), INK, 1.6)
    path(c, [(338, 95), (360, 95), (360, 22), (9, 22), (9, 95), (25, 95)], INK, 1.6, 2)
    for x in [25, 145, 218, 338]:
        dot(c, x, 95, INK, 3.8)
    for x, t in ((25, "s"), (145, "t")):
        label(c, x, 109, t, 14)
    for x, t in ((406, "Q"), (473, "R")):
        label(c, x, 142, t, 12, INK, "Helvetica-Bold")
    for k, (left, right) in enumerate([(0, 0), (1, 1), (0, 1), (1, 0)]):
        y = 121-k*28
        for j, (x, p) in enumerate([(406, left), (473, right)]):
            path(c, [(x-16, y), (x+16, y)], (TEAL, OCHRE)[p], 3)
        label(c, 440, y-4, "b" if left == right else "a", 16)
    c.showPage()
    c.save()


def switch():
    c = new("correspond", 188, "Switching between two blocks on the first pair of arms")
    # Two copies of the same contact are shown as one dot.
    for k, x in enumerate([172, 349]):
        y1, y2 = 139, 51
        for row, y in enumerate([y1, y2]):
            left, right = (36, y), (484, y)
            sign = -1 if row == 0 else 1
            center = (x, 95)
            a, b = x-43, x+43
            if k == 0:
                pts = [left, (87, y+sign*18), (a, y+sign*18), center,
                       (b, y+sign*18), (434, y+sign*18), right]
            else:
                pts = [left, (87, y-sign*17), (a, y-sign*17), center,
                       (b, y-sign*17), (434, y-sign*17), right]
            path(c, pts, GRAY, 1.0)
            if row == k:
                path(c, pts[:4], TEAL, 2.5, 1)
            else:
                path(c, pts[3:], TEAL, 2.5, 1)
        dot(c, x, 95, OCHRE, 4)
        sub(c, x-12, 90, "x", str(k))
    for k, (y, yr, tag) in enumerate([(139, 181, "Y"), (51, 9, "Z")]):
        path(c, [(484, y), (506, y), (506, yr), (14, yr), (14, y), (36, y)], OCHRE, 1.9, 2)
        sub(c, 109, yr + (-16 if not k else 9), "R", str(1-k))
        label(c, 24, y + (14 if not k else -22), tag, 15)
        dot(c, 36, y)
        dot(c, 484, y)
    c.showPage()
    c.save()


def bypass():
    c = new("crossroute", 139, "A bypass using one auxiliary line of each type")
    for y, name, start, stop in [(119, "i", 42, 111), (91, "l", 111, 230),
                                  (50, "k", 230, 408), (22, "j", 408, 490)]:
        label(c, 20, y-4, name, 15)
        path(c, [(42, y), (490, y)], GRAY, 1.0)
        arrow(c, (start, y), (stop, y), TEAL, 2.5)
    for x, u, v in [(111, 119, 91), (230, 91, 50), (408, 50, 22)]:
        path(c, [(x, u), (x, v)], TEAL, 1.6)
        dot(c, x, u, TEAL, 3.0)
        dot(c, x, v, TEAL, 3.0)
    for x, name in [(156, "first"), (350, "last")]:
        path(c, [(x, 22), (x, 119)], GRAY, .65)
        label(c, x, 126, name, 10, INK, "Helvetica")
        for y in (119, 22):
            dot(c, x, y, INK, 2.6)
    for x, y, text in [(271, 119, "g"), (55, 22, "h")]:
        dot(c, x, y, OCHRE)
        label(c, x, y + (8 if y == 119 else -15), text, 12, OCHRE)
    c.showPage()
    c.save()


if __name__ == "__main__":
    closure()
    diamonds()
    switch()
    bypass()
