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


def rotation():
    c=scene('nc-rotation',104)
    scaled=[.5,1,0,.75,.75,1,.25,.75]
    original=[-1,-1,-1,-1,-1,-1,0,0]
    penalty,adjusted=[0],[0]
    for y,w in zip(scaled,original):
        penalty.append(penalty[-1]+y)
        adjusted.append(adjusted[-1]+y+w)
    assert all(x<0 for x in adjusted[1:]) and penalty[3]<2<=penalty[4]<3
    X=lambda i: 37+36*i
    Y=lambda v: 36+11*v
    c.setFillColor(HexColor('#E3F2EF'))
    c.rect(X(4)-8,8,16,85,stroke=0,fill=1)
    for v in [0,2]:
        c.setDash(3,2)
        line(c,(X(0),Y(v)),(X(8)+10,Y(v)),GRAY,.7)
        c.setDash()
        word(c,23,Y(v)-3,str(v),9,GRAY)
    for key,series,col in [('Penalty',penalty,JADE),('Adjusted cost',adjusted,RUST)]:
        for i in range(8):
            line(c,(X(i),Y(series[i])),(X(i+1),Y(series[i+1])),col,1.3)
        for i,y in enumerate(series):
            dot(c,X(i),Y(y),2.5,col,col)
    word(c,343,87,'Penalty paid',10,JADE,'Helvetica-Bold','left')
    word(c,343,55,'Threshold = 2',9,GRAY,'Helvetica','left')
    word(c,343,22,'Adjusted cost',10,RUST,'Helvetica-Bold','left')
    for i in range(9):
        word(c,X(i),1,str(i),9,JADE if i==4 else GRAY,
             'Helvetica-Bold' if i==4 else 'Helvetica')
    word(c,X(4),95,'First crossing',9,JADE,'Helvetica-Bold')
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
    rotation()
    stages()
