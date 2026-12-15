"""Vector figures for profiles.tex. Requires ReportLab."""
from draw_figures import INK
from draw_figures import BORDER, GRAY, TEAL, OCHRE, label, dot
from draw_group import caption, PALE
from draw_klein import path, new
from draw_birkhoff import BLUE


def ring_layer():
    c = new("profiles-ring", 191, "A layer with three triangles")
    for dx in (0, 119):
        c.setFillColor(PALE)
        c.roundRect(157+dx, 21, 88, 142, 6, stroke=0, fill=1)
    for j, y in enumerate((135, 92, 49)):
        tri = [(184, y-11), (218, y-11), (201, y+15)]
        path(c, tri+[tri[0]], GRAY, .8)
        path(c, [tri[0], tri[2]] if j else [tri[1], tri[2]], BLUE, 2.6)
        dot(c, 320, y, INK, 4)
        if j == 0:
            path(c, [(70,y-11), tri[0]], OCHRE, 2.6)
            path(c, [(320,y), (452,y)], OCHRE, 2.6)
            for u, v in ((70, y-11), (452, y)):
                dot(c,u,v,OCHRE,4)
        else:
            path(c,[tri[1],(320,y)],BLUE,2.6)
        for pt in tri:
            dot(c, *pt, INK, 3.4)
    for x, t in ((70, "Previous right"), (201, "Left"), (320, "Right"), (452, "Next left")):
        label(c,x,171,t,12,INK,"Helvetica-Bold")
    caption(c, 108, 99, "1 red", 12, OCHRE)
    caption(c, 399, 109, "1 red", 12, OCHRE)
    caption(c, 258, 4, "One external partner per triangle", 12, BLUE)
    c.showPage()
    c.save()


def profiles():
    c = new("profiles-slice", 155, "Counts of two adjacent red blocks")
    for mid, only in ((136,False), (388,True)):
        def pt(i, j):
            return mid-53+i*35, 30+j*35
        for i in range(4):
            path(c,[pt(0,i),pt(3,i)],BORDER,.75)
            path(c,[pt(i,0),pt(i,3)],BORDER,.75)
            caption(c,mid-69, 26+35*i,str(i),11)
            caption(c,mid-53+35*i,12,str(i),11)
        if only:
            path(c,[pt(0,0),pt(3,3)],TEAL,1.8)
            for i in range(4):
                dot(c,*pt(i,i),TEAL,4.1)
            dot(c,*pt(1.5,1.5),OCHRE,4.5)
            caption(c,mid+43,68,"(1.5, 1.5)",11,OCHRE)
        else:
            for i in range(4):
                for j in range(4):
                    dot(c,*pt(i,j),GRAY,3)
        caption(c,mid,144, "Box of counts" if not only else "Equal adjacent counts", 11, INK)
    path(c, [(260, 12), (260, 140)], BORDER, .7)
    c.showPage()
    c.save()


if __name__ == "__main__":
    ring_layer()
    profiles()
