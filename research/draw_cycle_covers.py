"""Produce the three vector figures for negative-cycles.tex with ReportLab."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white

OUT=Path('tmp/pdfs')
OUT.mkdir(parents=True, exist_ok=True)
NAVY=HexColor('#182F40')
JADE=HexColor('#00695F')
RUST=HexColor('#9F4025')
GRAY=HexColor('#4E6677')
WIRE=HexColor('#C5D1D5')
GRID=HexColor('#D5DFE5')
W=470


def scene(name,height):
    c=Canvas(str(OUT/(name+'.pdf')),pagesize=(W,height),invariant=1)
    c.setTitle(name)
    c.setLineCap(1)
    return c


def word(c,x,y,s,pt=10,color=NAVY,face='Helvetica',where='middle'):
    c.setFont(face,pt)
    c.setFillColor(color)
    f={'middle':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[where]
    f(x,y,s)


def line(c,p,q,color=GRAY,lw=.75):
    c.setStrokeColor(color)
    c.setLineWidth(lw)
    c.line(*p,*q)


def dot(c,x,y,r,col,fill=white):
    c.setStrokeColor(col)
    c.setLineWidth(1.15)
    c.setFillColor(fill)
    c.circle(x,y,r,fill=1,stroke=1)


def medians():
    c=scene('nc-medians',134)
    heights=[0,1,2,2,1,1,0,-1,-2,-3,-4,-5,-4,-4,-5,-6]
    points=[(22+i*25,89+11*v) for i,v in enumerate(heights)]
    line(c,(209.5,16),(209.5,113),GRID,.8)
    word(c,108,124,'Earlier block',10,JADE,'Helvetica-Bold')
    word(c,310,124,'Later block',10,RUST,'Helvetica-Bold')
    for i in (0,1):
        col=[JADE,RUST][i]
        level=[1,-4][i]
        x0=9+200*i
        y=89+11*level
        c.setDash(3,3)
        line(c,(x0,y),(x0+198,y),col,.9)
        c.setDash()
        word(c,x0+99,3,'Median +1' if i==0 else 'Median -4',10,col)
    for p,q in zip(points,points[1:]):
        line(c,p,q,NAVY,1.1)
    for i,(x,y) in enumerate(points):
        hit=heights[i]>=1 if i<8 else heights[i]<=-4
        col=JADE if i<8 else RUST
        dot(c,x,y,3.65,col if hit else GRAY,col if hit else white)
    c.setDash(2,2)
    for y,col in [(100,JADE),(45,RUST)]:
        line(c,(407,y),(432,y),col,.8)
    c.setDash()
    line(c,(432,45),(432,100),NAVY)
    for y in (45,100):
        line(c,(428,y),(436,y),NAVY)
    word(c,442,76,'Drop',9.2,NAVY,'Helvetica','left')
    word(c,452,61,'5',11.6,NAVY,'Helvetica-Bold')
    c.save()


def sweep():
    c=scene('nc-window',93)
    X=lambda a: 18+18*a
    lo,hi=4,16
    c.setFillColor(HexColor('#E2F2EE'))
    c.rect(X(lo),16,X(hi)-X(lo),54,stroke=0,fill=1)
    for i in range(25):
        line(c,(X(i),23),(X(i),26 if i%4 else 30),GRAY,.5)
        if not i%4:word(c,X(i),4,str(i),9.2,GRAY)
    line(c,(X(0),23),(X(24),23),GRAY,.7)
    for j,k in [(lo,1),(hi,-1)]:
        line(c,(X(j),20),(X(j),70),JADE,1)
        line(c,(X(j),70),(X(j)+5*k,70),JADE,1)
    word(c,X(10),80,'Interval of length 12',10,JADE,'Helvetica-Bold')
    marks=[0,3,6,6,8,11,12,15,18,21]
    line(c,(X(0),45),(X(24),45),WIRE,2)
    line(c,(X(6),45),(X(16),45),JADE,2)
    line(c,(X(16),45),(X(18),45),RUST,2)
    for j,x in enumerate(marks):
        col=JADE if lo<=x<hi else GRAY
        y=45 if x!=6 else 41+8*(j-2)
        dot(c,X(x),y,3,col,col if col==JADE else white)
    line(c,(X(17),50),(X(17.8),68),RUST)
    word(c,X(18.2),68,'Overhang',9.4,RUST,'Helvetica','left')
    word(c,X(6)+7,56,'Two starts',8.8,JADE,'Helvetica','left')
    c.save()


def stages():
    c=scene('nc-stage',143)
    X=[15,92,169,246]
    Y=[34,70,106]
    for i in range(3):
        for a in Y:
            for b in Y:
                line(c,(X[i],a),(X[i+1],b),WIRE,.7)
    for j in [0,1]:
        line(c,(X[1],Y[1]),(X[2],Y[j]),JADE,2.2)
    for i,lab in enumerate(['Buffer','A','B','Buffer']):
        word(c,X[i],128,lab,9.8,GRAY if len(lab)>1 else NAVY,'Helvetica-Bold')
        for y in Y:
            dot(c,X[i],y,4.6,NAVY)
    word(c,130,6,'All arcs point right. Two marked pairs share a row.',9.2,GRAY)
    line(c,(272,2),(272,137),GRID,.8)
    for k,start in enumerate([289,386]):
        for i in range(3):
            for j in range(3):
                ink=(i,j) in ([(1,0),(1,1)] if not k else [(0,0),(1,1)])
                c.setStrokeColor(white)
                c.setLineWidth(1.5)
                c.setFillColor(JADE if ink else HexColor('#DCE6E9'))
                c.rect(start+22*j,37+i*22,22,22,stroke=1,fill=1)
        word(c,start+33,15,'Rank '+str(k+1),10,JADE,'Helvetica-Bold')
    word(c,370,128,'Same number of marks',10,NAVY,'Helvetica-Bold')
    c.save()


if __name__=='__main__':
    medians()
    sweep()
    stages()
