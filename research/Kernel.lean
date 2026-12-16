import Init

/-! The representative partners and the uniform spectrum identity used in
degree-gap.md. Research draft · Awaiting independent review.
No algorithm for unrestricted Exact Matching is assumed here. -/
namespace DegreeKernel
open Classical

section Partners
variable {X Y : Type} {E J M : X → Y → Prop} {x z : X} {y : Y}

structure Matching (E J : X → Y → Prop) : Prop where
  edge : ∀ {x y}, J x y → E x y
  left : ∀ {x y z}, J x y → J x z → y=z
  right : ∀ {x z y}, J x y → J z y → x=z

def Covers (J : X → Y → Prop) (x : X) := ∃ y, J x y
def Uses (J : X → Y → Prop) (y : Y) := ∃ x, J x y

/-- A maximum cardinality matching in a finite graph has this property. -/
def MaximalDomain (E J : X → Y → Prop) :=
  ∀ P, Matching E P → (∀ x, Covers J x → Covers P x) → ∀ x, Covers P x → Covers J x

inductive Reach (J M : X → Y → Prop) : X → Prop where
  | start {x : X} {y : Y} : M x y → ¬ Uses J y → Reach J M x
  | step {x z : X} {y : Y} : Reach J M x → J x y → M z y → Reach J M z

theorem inside (h : Reach J M x) : Covers M x := by
  cases h with
  | start h _ => exact ⟨_,h⟩
  | step _ _ h => exact ⟨_,h⟩

theorem back (a : Matching E J) (b : Matching E M) (h : Reach J M x)
    (m : M x y) (j : J z y) : Reach J M z := by
  cases h with
  | start e no =>
    cases b.left e m
    exact False.elim (no ⟨_,j⟩)
  | step hx g e =>
    cases b.left e m
    cases a.right g j
    exact hx

def Mix (D : X → Prop) (P Q : X → Y → Prop) (x : X) (y : Y) :=
  (D x ∧ P x y) ∨ (¬D x ∧ Q x y)

theorem exchange {D : X → Prop} (a : Matching E J) (b : Matching E M)
    (closed : ∀ {x z y}, D x → J x y → M z y → D z) :
    Matching E (Mix D J M) := by
  constructor
  · rintro x y (⟨_,h⟩|⟨_,h⟩)
    · exact a.edge h
    · exact b.edge h
  · rintro x y z (⟨d,h⟩|⟨d,h⟩) (⟨e,k⟩|⟨e,k⟩)
    · exact a.left h k
    · exact False.elim (e d)
    · exact False.elim (d e)
    · exact b.left h k
  · rintro x z y (⟨d,h⟩|⟨d,h⟩) (⟨e,k⟩|⟨e,k⟩)
    · exact a.right h k
    · exact False.elim (e (closed d h k))
    · exact False.elim (d (closed e k h))
    · exact b.right h k

theorem representative (a : Matching E J) (maximal : MaximalDomain E J)
    (b : Matching E M) :
    ∃ P, Matching E P ∧ (∀ x, Covers M x ↔ Covers P x) ∧
      (∀ y, Uses P y → Uses J y) := by
  let D := Reach J M
  have augment := exchange (D:=D) b a (back a b)
  have old : ∀ x, Covers J x → Covers (Mix D M J) x := by
    rintro x ⟨y,h⟩
    by_cases d : D x
    · obtain ⟨v,m⟩ := inside d
      exact ⟨v,.inl ⟨d,m⟩⟩
    · exact ⟨y,.inr ⟨d,h⟩⟩
  have covered : ∀ x, D x → Covers J x := by
    intro x d
    obtain ⟨y,m⟩ := inside d
    exact maximal _ augment old x ⟨y,.inl ⟨d,m⟩⟩
  refine ⟨Mix D J M, exchange a b (fun d j m => Reach.step d j m),?_,?_⟩
  · intro x
    constructor
    · rintro ⟨y,m⟩
      by_cases d : D x
      · obtain ⟨z,j⟩ := covered x d
        exact ⟨z,.inl ⟨d,j⟩⟩
      · exact ⟨y,.inr ⟨d,m⟩⟩
    · rintro ⟨y,⟨d,_⟩|⟨_,m⟩⟩
      · exact inside d
      · exact ⟨y,m⟩
  · rintro y ⟨x,⟨_,j⟩|⟨d,m⟩⟩
    · exact ⟨x,j⟩
    · exact byContradiction (fun no => d (Reach.start m no))

end Partners


abbrev Costs := Int → Prop

def Plus (C D : Costs) : Costs := fun z => ∃ x y, C x ∧ D y ∧ z=x+y

/-- The additive progression has step two and includes both endpoints. -/
def Adds (C D : Costs) (a l : Int) :=
  ∀ t, C t ↔ ∃ x j, D x ∧ 0≤j ∧ j≤l ∧ t=a+x+2*j

variable {a b l k t x y u v d r : Int} {C D E F : Costs}

theorem split (l₀ : 0≤l) (k₀ : 0≤k) (lo : 0≤x) (hi : x≤l+k) :
    ∃ i j : Int, 0≤i ∧ i≤l ∧ 0≤j ∧ j≤k ∧ x=i+j := by
  by_cases h : x≤l
  · exact ⟨x,0,lo,h,by omega,k₀,by omega⟩
  · exact ⟨l,x-l,l₀,by omega,by omega,by omega,by omega⟩

theorem seq (f : Adds C D a l) (g : Adds D E b k) (l₀ : 0≤l) (k₀ : 0≤k) :
    Adds C E (a+b) (l+k) := by
  intro t
  rw [f t]
  constructor
  · rintro ⟨z,i,h,p,q,e⟩
    obtain ⟨w,j,hw,c,d,r⟩ := (g z).mp h
    exact ⟨w,i+j,hw,by omega,by omega,by omega⟩
  · rintro ⟨w,x,h,p,q,e⟩
    obtain ⟨i,j,ci,di,cj,dj,r⟩ := split l₀ k₀ p q
    refine ⟨b+w+2*j,i,(g _).mpr ⟨w,j,h,cj,dj,rfl⟩,ci,di,by omega⟩

theorem combine (f : Adds C D a l) (g : Adds E F b k) (l₀ : 0≤l) (k₀ : 0≤k) :
    Adds (Plus C E) (Plus D F) (a+b) (l+k) := by
  intro t
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    obtain ⟨v,i,hv,p,q,r⟩ := (f x).mp hx
    obtain ⟨w,j,hw,c,d,s⟩ := (g y).mp hy
    exact ⟨v+w,i+j,⟨v,w,hv,hw,rfl⟩,by omega,by omega,by omega⟩
  · rintro ⟨_,x,⟨v,w,hv,hw,rfl⟩,p,q,e⟩
    obtain ⟨i,j,ci,di,cj,dj,r⟩ := split l₀ k₀ p q
    exact ⟨_,_,(f _).mpr ⟨v,i,hv,ci,di,rfl⟩,(g _).mpr ⟨w,j,hw,cj,dj,rfl⟩,by omega⟩

/-- Keep the exterior choice implicit. Its cost and identity need no guess. -/
theorem uniform {I : Type} (outside : I → Int) (A B : I → Costs)
    (f : ∀ i, Adds (A i) (B i) a l) :
    Adds (fun t=>∃ i, A i (t-outside i)) (fun t=>∃ i, B i (t-outside i)) a l := by
  intro t
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,j,g,p,q,e⟩ := (f i _).mp h
    exact ⟨x+outside i,j,⟨i,by simpa using g⟩,p,q,by omega⟩
  · rintro ⟨x,j,⟨i,g⟩,p,q,e⟩
    exact ⟨i,(f i _).mpr ⟨_,j,g,p,q,by omega⟩⟩

/-- Same-type red if θ holds. i,j count the within-type edges and
m counts the pairs meeting both types. -/
def Clique (θ : Bool) (x y : Int) : Costs := fun z =>
  ∃ i j m : Int, 0≤i ∧ 0≤j ∧ 0≤m ∧ x=2*i+m ∧ y=2*j+m ∧
    z=(if θ then i+j else m)

theorem cliqueBalanced (θ : Bool) (h : 0≤r) (p : 2*r≤x) (q : 2*r≤y) :
    Adds (Clique θ x y) (Clique θ (x-2*r) (y-2*r)) 0 r := by
  intro t
  constructor
  · rintro ⟨i,j,m,u,v,w,eq,eq',z⟩
    let d := min r (m/2)
    have hd : 0≤d ∧ d≤r ∧ 2*d≤m ∧ r-d≤i ∧ r-d≤j := by
      unfold d;omega
    refine ⟨if θ then i-(r-d)+(j-(r-d)) else m-2*d, if θ then r-d else d,
      ⟨i-(r-d),j-(r-d),m-2*d,by omega,by omega,by omega,by omega,by omega,rfl⟩,?_⟩
    cases θ <;> simp at z ⊢ <;> omega
  · rintro ⟨_,e,⟨i,j,m,u,v,w,eq,eq',rfl⟩,p',q',z⟩
    let d := if θ then r-e else e
    have hd : 0≤d ∧ d≤r := by unfold d;split <;> omega
    refine ⟨i+(r-d),j+(r-d),m+2*d,by omega,by omega,by omega,by omega,by omega,?_⟩
    cases θ <;> simp [d] at z ⊢ <;> omega

theorem cliqueForced (θ : Bool) (h : 0≤r) (p : y+2*r≤x) :
    Adds (Clique θ x y) (Clique θ (x-2*r) y) (if θ then r else 0) 0 := by
  intro t
  constructor
  · rintro ⟨i,j,m,u,v,w,eq,eq',z⟩
    refine ⟨if θ then i-r+j else m,0,⟨i-r,j,m,by omega,v,w,by omega,eq',rfl⟩,
      by omega,by omega,?_⟩
    cases θ <;> simp at z ⊢ <;> omega
  · rintro ⟨_,d,⟨i,j,m,u,v,w,eq,eq',rfl⟩,p',q',z⟩
    refine ⟨i+r,j,m,by omega,v,w,by omega,eq',?_⟩
    cases θ <;> simp at z ⊢ <;> omega


/-- x,y are row populations, u,v are column populations. b,c count
the red cells of the two by two transport table. -/
def Board (x y u v : Int) : Costs := fun z =>
  ∃ a b c d : Int, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧
    x=a+b ∧ y=c+d ∧ u=a+c ∧ v=b+d ∧ z=b+c

theorem boardBalanced (h : 0≤r) (f : r≤x) (g : r≤y) (p : r≤u) (q : r≤v) :
    Adds (Board x y u v) (Board (x-r) (y-r) (u-r) (v-r)) 0 r := by
  intro t
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩
    let j := min r (min b c)
    have good : 0≤j ∧ j≤r ∧ j≤b ∧ j≤c ∧ r-j≤a ∧ r-j≤d := by
      unfold j;omega
    exact ⟨b+c-2*j,j,⟨a-(r-j),b-j,c-j,d-(r-j),by omega,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
      by omega,by omega,by omega⟩
  · rintro ⟨z,j,⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩,m,n,e⟩
    exact ⟨a+(r-j),b+j,c+j,d+(r-j),by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega⟩

/-- Remove r pairs from the second row and first column, all red. -/
theorem boardCross (h : 0≤r) (p : x+r≤u) :
    Adds (Board x y u v) (Board x (y-r) (u-r) v) r 0 := by
  intro t
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩
    exact ⟨t-r,0,⟨a,b,c-r,d,ha,hb,by omega,hd,X,by omega,by omega,V,by omega⟩,
      by omega,by omega,by omega⟩
  · rintro ⟨z,j,⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩,m,n,e⟩
    exact ⟨a,b,c+r,d,ha,hb,by omega,hd,X,by omega,by omega,V,by omega⟩

/-- Remove r pairs from the second row and second column, all blue. -/
theorem boardSame (h : 0≤r) (p : x+r≤v) :
    Adds (Board x y u v) (Board x (y-r) u (v-r)) 0 0 := by
  intro t
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩
    exact ⟨t,0,⟨a,b,c,d-r,ha,hb,hc,by omega,X,by omega,U,by omega,Z⟩,
      by omega,by omega,by omega⟩
  · rintro ⟨z,j,⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩,m,n,e⟩
    exact ⟨a,b,c,d+r,ha,hb,hc,by omega,X,by omega,U,by omega,by omega⟩

theorem boardTranspose (x y u v : Int) :
    Board x y u v = Board u v x y := by
  funext z
  apply propext
  constructor <;> rintro ⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩ <;>
    exact ⟨a,c,b,d,ha,hc,hb,hd,U,V,X,Y,by omega⟩

theorem boardReverse (x y u v : Int) :
    Board x y u v = Board y x v u := by
  funext z
  apply propext
  constructor <;> rintro ⟨a,b,c,d,ha,hb,hc,hd,X,Y,U,V,Z⟩ <;>
    exact ⟨d,c,b,a,hd,hc,hb,ha,by omega,by omega,by omega,by omega,by omega⟩

theorem cliqueReverse (θ : Bool) (x y : Int) :
    Clique θ x y = Clique θ y x := by
  funext z
  apply propext
  constructor <;> rintro ⟨i,j,m,h,k,g,p,q,e⟩ <;>
    exact ⟨j,i,m,k,h,g,q,p,by rw [Int.add_comm];exact e⟩

/-- Clip the even interval using only the number of pairs in the kernel. -/
theorem clip (h : Adds C D a l) (bound : ∀ x,D x → 0≤x ∧ x≤k) (t : Int) :
    let i := max 0 ((t-a-k+1)/2)
    let j := min l ((t-a)/2)
    (C t ↔ i≤j ∧ ∃ x r, D x ∧ 0≤r ∧ r≤j-i ∧ t-a-2*i=x+2*r) ∧
    2*(j-i)≤k := by
  dsimp
  constructor
  · rw [h t]
    constructor
    · rintro ⟨x,z,d,p,q,e⟩
      have := bound x d
      refine ⟨by omega, x,z-max 0 ((t-a-k+1)/2),d,by omega,by omega,by omega⟩
    · rintro ⟨_,x,r,d,p,q,e⟩
      exact ⟨x,r+max 0 ((t-a-k+1)/2),d,by omega,by omega,by omega⟩
  · omega


/-- Size bounds after all the indicated removals. p and q are guards. -/
theorem cliqueSize {p q : Int} (gy : q≤y) (hp : 0≤p) (hq : 0≤q) :
    let r := min (x-p) (y-q)/2
    let m := x-2*r
    let n := y-2*r
    let h := max 0 (m-p-n)/2
    n-q≤m-p → 0≤r ∧ p≤m-2*h ∧ q≤n ∧ m+n-2*h≤2*(p+q)+3 := by
  dsimp;omega

theorem boardSize {p q g h s : Int} (gx : p=x) (gy : q≤y) (gu : g≤u) (gv : h≤v)
    (hp : 0≤p) (hq : 0≤q) (hg : 0≤g) (hh : 0≤h)
    (low : x+y≤u+v+s) (high : u+v≤x+y+s) :
    let d := min (y-q) (max 0 (u-g-x))
    let e := min (y-d-q) (max 0 (v-h-x))
    0≤d ∧ 0≤e ∧ q≤y-d-e ∧ g≤u-d ∧ h≤v-e ∧ x+y+u+v-2*(d+e)≤4*(p+q+g+h)+s := by
  dsimp;omega

/-- Interval around the interior of a list with integer gaps at most five.
Having all changes from zero through four suffices to cover it. -/
theorem fill (left : a≤t) (right : t≤b+4)
    (gap : ∀ x, a≤x → x≤b → ∃ y, C y ∧ y≤x ∧ x≤y+4)
    (top : C b) : ∃ y j, C y ∧ 0≤j ∧ j≤4 ∧ t=y+j := by
  by_cases z : t≤b
  · obtain ⟨y,h,p,q⟩ := gap t left z
    exact ⟨y,t-y,h,by omega,by omega,by omega⟩
  · exact ⟨b,t-b,top,by omega,by omega,by omega⟩

theorem twoIntervals {s : Int} (len₁ : x+3*s≤y) (close₂ : u≤x+3*s)
    (lo : x≤a+24) (hi : b-24≤v)
    (left : ∀ i, x≤i → i≤y → D i) (right : ∀ i, u≤i → i≤v → D i)
    (near : ∀ i, C i → i≤a+24 ∨ b-24≤i → D i) (sound : ∀ i, D i → C i) :
    C=D := by
  funext z
  apply propext
  refine ⟨?_,sound z⟩
  intro hz
  by_cases h : z≤a+24 ∨ b-24≤z
  · exact near _ hz h
  by_cases p : z≤y
  · exact left _ (by omega) p
  · exact right _ (by omega) (by omega)


section Colors
variable {X Y : Type}

/-- Includes the cases of duplicated rows or columns, when the identity is
automatic. Distinct rows and columns give the ordinary four-cycle equation. -/
def Square (E : X → Y → Prop) (w : X → Y → Bool) :=
  ∀ a b u v, E a u → E a v → E b u → E b v →
    (w a u ^^ w b u)=(w a v ^^ w b v)

def Triple (E : X → Y → Prop) :=
  ∀ a b c, ∃ v, E a v ∧ E b v ∧ E c v

theorem xorBoard {E : X → Y → Prop} {w : X → Y → Bool}
    (root : X) (dense : Triple E) (square : Square E w)
    (active : ∀ y, ∃ x, E x y) :
    ∃ (h : X → Bool) (k : Y → Bool), ∀ x y, E x y → w x y=(h x ^^ k y) := by
  let v := fun x => (dense x root root).choose
  have av : ∀ x, E x (v x) ∧ E root (v x) ∧ E root (v x) :=
    fun x => (dense x root root).choose_spec
  let u := fun y => (active y).choose
  have eu : ∀ y, E (u y) y := fun y => (active y).choose_spec
  let h := fun x => w x (v x) ^^ w root (v x)
  let k := fun y => w (u y) y ^^ h (u y)
  refine ⟨h,k,?_⟩
  intro x y e
  obtain ⟨t,xt,yt,rt⟩ := dense x (u y) root
  have f : h x=(w x t ^^ w root t) :=
    square x root _ _ (av x).1 xt (av x).2.1 rt
  have g : h (u y)=(w (u y) t ^^ w root t) :=
    square (u y) root _ _ (av _).1 yt (av _).2.1 rt
  have d := square x (u y) t y xt e yt (eu _)
  unfold k
  rw [f,g]
  generalize w x t=a, w (u y) t=b, w root t=c, w x y=i, w (u y) y=j at d ⊢
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> first | rfl | contradiction

theorem xorClique {E : X → X → Prop} {w : X → X → Bool}
    (root : X) (dense : Triple E) (square : Square E w)
    (symm : ∀ x y,E x y → E y x) (same : ∀ x y,E x y → w x y=w y x) :
    ∃ (h : X → Bool) (θ : Bool), ∀ x y, E x y → w x y=(h x ^^ h y ^^ θ) := by
  have active : ∀ y, ∃ x, E x y := by
    intro y
    obtain ⟨v,h,_⟩ := dense y y y
    exact ⟨_,symm _ _ h⟩
  obtain ⟨h,k,t⟩ := xorBoard root dense square active
  have common : ∀ x y,E x y → (h x ^^ k x)=(h y ^^ k y) := by
    intro x y e
    have d := same x y e
    rw [t _ _ e,t _ _ (symm _ _ e)] at d
    generalize h x=a, h y=b, k x=c, k y=j at d ⊢
    cases a <;> cases b <;> cases c <;> cases j <;> first | rfl | contradiction
  refine ⟨h,h root ^^ k root,?_⟩
  intro x y e
  obtain ⟨v,hv,hr,_⟩ := dense y root root
  have eq := (common _ _ hr).trans (common _ _ hv).symm
  rw [t x y e,eq]
  cases h x <;> cases h y <;> cases k y <;> decide

end Colors


/-- In this orientation x is the population with residual excess.
All guard uses can vary after choosing both removals. -/
theorem cliqueAll (θ : Bool) {p q : Int} (hp : 0≤p) (hq : 0≤q)
    (gy : q≤y) (ord : y-q≤x-p) :
    let r := (y-q)/2
    let d := max 0 (x-y-p)/2
    p≤x-2*r-2*d ∧ q≤y-2*r ∧ x+y-4*r-2*d≤2*(p+q)+3 ∧
    ∀ i j : Int, 0≤i → i≤p → 0≤j → j≤q →
    Adds (Clique θ (x-i) (y-j)) (Clique θ (x-2*r-2*d-i) (y-2*r-j))
      (if θ then d else 0) r := by
  let r := (y-q)/2
  let d := max 0 (x-y-p)/2
  dsimp
  have hr : 0≤r := by unfold r; omega
  have hd : 0≤d := by unfold d; omega
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i j i₀ i₁ j₀ j₁
  have first := cliqueBalanced (x:=x-i) (y:=y-j) θ hr (by unfold r;omega) (by unfold r;omega)
  have next : Adds (Clique θ (x-i-2*r) (y-j-2*r))
      (Clique θ (x-i-2*r-2*d) (y-j-2*r)) (if θ then d else 0) 0 := by
    by_cases h : d=0
    · rw [h]
      simp only [Int.mul_zero, Int.sub_zero,ite_self]
      intro t
      constructor
      · exact fun g=>⟨t,0,g,by omega,by omega,by omega⟩
      · rintro ⟨z,e,g,l,n,k⟩
        rwa [show t=z by omega]
    · exact cliqueForced θ hd (by unfold d at *;omega)
  have res := seq first next hr (Int.le_refl _)
  rw [Int.zero_add,Int.add_zero,show x-i-2*r-2*d=x-2*r-2*d-i by omega,
      show y-j-2*r=y-2*r-j by omega] at res
  exact res

theorem zeroStep (C : Costs) : Adds C C 0 0 := by
  intro t
  constructor
  · exact fun h=>⟨t,0,h,by omega,by omega,by omega⟩
  · rintro ⟨z,e,g,l,n,k⟩
    rwa [show t=z by omega]

/-- After the balanced trim, the first row consists entirely of
protected vertices. r and d are the forced cross and same removals. -/
theorem boardAll {p q g h : Int} (xp : x=p) (gy : q≤y) :
    let r := min (y-q) (max 0 (u-g-x))
    let d := min (y-r-q) (max 0 (v-h-x))
    ∀ i j k l : Int, 0≤i → i≤p → 0≤j → j≤q → 0≤k → k≤g → 0≤l → l≤h →
    Adds (Board (x-i) (y-j) (u-k) (v-l))
      (Board (x-i) (y-r-d-j) (u-r-k) (v-d-l)) r 0 := by
  intro r d i j k l hi _ _ hj _ hk _ hl
  have hr : 0≤r ∧ r≤y-q := by unfold r;omega
  have hd : 0≤d := by unfold d;omega
  have cross : Adds (Board (x-i) (y-j) (u-k) (v-l))
      (Board (x-i) (y-j-r) (u-k-r) (v-l)) r 0 := by
    by_cases a : r=0
    · rw [a, Int.sub_zero, Int.sub_zero]
      exact zeroStep _
    · exact boardCross hr.1 (by unfold r at *;omega)
  have same : Adds (Board (x-i) (y-j-r) (u-k-r) (v-l))
      (Board (x-i) (y-j-r-d) (u-k-r) (v-l-d)) 0 0 := by
    by_cases a : d=0
    · rw [a,Int.sub_zero,Int.sub_zero]
      exact zeroStep _
    · exact boardSame hd (by unfold d at *;omega)
  have res := seq cross same (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero,show y-j-r-d=y-r-d-j by omega,
      show u-k-r=u-r-k by omega, show v-l-d=v-d-l by omega] at res
  exact res


/-- A single pair of cuts on the populations, independent of how
external uses are later distributed among the protected vertices. -/
theorem boardCut {p q g h s : Int} (hp : 0≤p) (hq : 0≤q) (hg : 0≤g) (hh : 0≤h)
    (gx : p≤x) (gy : x-p≤y-q) (gu : x-p≤u-g) (gv : x-p≤v-h)
    (low : x+y≤u+v+s) (high : u+v≤x+y+s) :
    ∃ X Y U V α : Int, p≤X ∧ q≤Y ∧ g≤U ∧ h≤V ∧ 0≤α ∧
      X+Y+U+V≤4*(p+q+g+h)+s ∧
      ∀ i j k l : Int, 0≤i → i≤p → 0≤j → j≤q → 0≤k → k≤g → 0≤l → l≤h →
      Adds (Board (x-i) (y-j) (u-k) (v-l))
        (Board (X-i) (Y-j) (U-k) (V-l)) α (x-p) := by
  let w := x-p
  have hw : 0≤w := by unfold w;omega
  have hwx : p=x-w := by unfold w;omega
  have hwy : q≤y-w := by unfold w;omega
  have hwu : g≤u-w := by unfold w;omega
  have hwv : h≤v-w := by unfold w;omega
  let r := min (y-w-q) (max 0 (u-w-g-(x-w)))
  let d := min (y-w-r-q) (max 0 (v-w-h-(x-w)))
  have sz := boardSize (s:=s) hwx hwy hwu hwv hp hq hg hh (by omega) (by omega)
  change 0≤r ∧ 0≤d ∧ q≤y-w-r-d ∧ g≤u-w-r ∧ h≤v-w-d ∧
    x-w+(y-w)+(u-w)+(v-w)-2*(r+d)≤4*(p+q+g+h)+s at sz
  refine ⟨x-w,y-w-r-d,u-w-r,v-w-d,r,by omega,by omega,by omega,
    by omega,by omega,by omega,?_⟩
  intro i j k l hi pi hj qj hk gk hl bh
  have early := boardBalanced (x:=x-i) (y:=y-j) (u:=u-k) (v:=v-l)
    hw (by omega) (by omega) (by omega) (by omega)
  rw [show x-i-w=x-w-i by omega, show y-j-w=y-w-j by omega,
      show u-k-w=u-w-k by omega, show v-l-w=v-w-l by omega] at early
  have late := boardAll (u:=u-w) (v:=v-w) hwx.symm hwy i j k l hi pi hj qj hk gk hl bh
  have res := seq early late hw (by omega)
  rw [Int.zero_add,Int.add_zero] at res
  exact res

end DegreeKernel

#print axioms DegreeKernel.representative
#print axioms DegreeKernel.seq
#print axioms DegreeKernel.combine
#print axioms DegreeKernel.uniform
#print axioms DegreeKernel.cliqueBalanced
#print axioms DegreeKernel.cliqueForced
#print axioms DegreeKernel.boardBalanced
#print axioms DegreeKernel.boardCross
#print axioms DegreeKernel.boardSame
#print axioms DegreeKernel.boardReverse
#print axioms DegreeKernel.boardTranspose
#print axioms DegreeKernel.cliqueReverse
#print axioms DegreeKernel.clip
#print axioms DegreeKernel.cliqueSize
#print axioms DegreeKernel.boardSize
#print axioms DegreeKernel.fill
#print axioms DegreeKernel.twoIntervals
#print axioms DegreeKernel.xorBoard
#print axioms DegreeKernel.xorClique
#print axioms DegreeKernel.cliqueAll
#print axioms DegreeKernel.boardAll
#print axioms DegreeKernel.boardCut
