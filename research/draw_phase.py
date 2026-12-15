"""ReportLab illustrations for beyond-two.tex."""
from draw_figures import INK, TEAL, OCHRE, GRAY, BORDER, label, dot, white
from draw_group import TINT, caption
from draw_klein import new, path
from draw_birkhoff import SKY, BLUE
from interior import example


def branch():
    c = new("phase-branch", 181, "How the two lifted paths pass through one center")
    for mid, split in ((130, True), (390, False)):
        center = (mid, 120)
        left, right = (mid-98, 34), (mid+98, 34)
        if split:
            nodes = [left, (mid-98, 83), (mid-49, 120), center,
                     (mid+49, 120), (mid+98, 83), right]
            color = TEAL
        else:
            nodes = [left, (mid, 34), right]
            color = OCHRE
            c.setDash(3, 3)
            path(c, [nodes[1], (mid, 77), center], GRAY, 2)
            c.setDash()
            for node, tag in ((center, "i"), ((mid, 77), "v")):
                dot(c, *node, GRAY, 4)
                label(c, node[0]+14, node[1]-4, tag, 14)
            caption(c, mid+61, 77, "shared prefix", 10)
        path(c, nodes, color, 2.4)
        for i, pt in enumerate(nodes):
            if i % 2 == 0:
                c.setFillColor(color)
                c.rect(pt[0]-4, pt[1]-4, 8, 8, stroke=0, fill=1)
            else:
                dot(c, *pt, color, 4.1)
        for x, txt in ((left[0], "p"), (right[0], "j")):
            label(c, x, 14, txt, 14)
        if split:
            for x, y, txt in ((mid-98, 91, "u"), (mid+98, 91, "y"), (mid-49, 132, "v"),
                              (mid+49, 132, "z"), (mid, 132, "i")):
                label(c, x, y, txt, 14)
        else:
            label(c, mid, 15, "u", 14)
        tag = "Distinct branches" if split else "Same branch"
        label(c, mid, 161, tag, 14, INK, "Helvetica-Bold")
        caption(c, mid, 57, "6 edges" if split else "", 14, color)
        if not split:
            caption(c, mid-55, 56, "2 edges", 14, color)
    path(c, [(260, 13), (260, 168)], BORDER, .8)
    c.showPage()
    c.save()


def board():
    c = new("phase-board", 237, "A board with an interior missing determinant coefficient")
    b = example()
    p = (1, 2, 0, 3, 9, 4, 6, 8, 5, 7, 11, 10)
    q = b.partner(p)
    for x, perm, name in [(131, p, "First term"), (389, q, "Partner")]:
        label(c, x, 222, name, 13, INK, "Helvetica-Bold")
        for i in range(12):
            caption(c, x-105, 186-16*i, str(i), 9, INK)
            caption(c, x-88+16*i, 203, str(i), 9, INK)
        for i, row in enumerate(b.matrix):
            for j, col in enumerate(row):
                color, pale = (BLUE, SKY) if col == "B" else (OCHRE, TINT)
                left, top = x-96+j*16, 197-i*16
                c.setFillColor(color if perm[i] == j else pale)
                c.rect(left+.5, top-15.5, 15, 15, stroke=0, fill=1)
                if perm[i] == j:
                    label(c, left+8, top-11.2, col, 9, white, "Helvetica-Bold")
        for i in b.cores[1].rows:
            c.setLineWidth(1.25)
            c.setStrokeColor(TEAL)
            c.rect(x-96+4*16, 197-16*(i+1), 4*16, 16, stroke=1, fill=0)
    c.showPage()
    c.save()


if __name__ == "__main__":
    branch()
    board()
