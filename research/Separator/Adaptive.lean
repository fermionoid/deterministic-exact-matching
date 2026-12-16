import Separator.Profile

/-! A separator with cost depending on its scale. Summing the allotted
radii across all clique restarts saves one logarithmic factor. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {A U : V → Prop} {d : V → Nat}
  {a m W L j g u : Nat}

def ScaledSplit (G : Graph V) (a L : Nat) :=
  ∃ g u X D, g ≤ L ∧ 2^g*u ≤ G.vs.length ∧ Split G (a/(g+1)) u X D

theorem restoreSplit (G : Graph V) {K : V → Prop}
    (child : ScaledSplit (enlarged G K) a L) : ScaledSplit G a L := by
  obtain ⟨g,u,X,D,gl,small,h⟩ := child
  refine ⟨g,u,X,D,gl,small,⟨h.separate,?_,h.order,h.reach,h.nontrivial,?_⟩,?_⟩
  · exact fun i j hi e => h.boundary i j hi (.inl e)
  · intro p hp
    exact h.cost p ⟨hp.1, fun i => (hp.2 i).imp_right Or.inl⟩
  · intro C sub conn
    apply h.balance C sub
    intro x y hx hy
    have path := conn x y hx hy
    clear hy
    induction path with
    | refl z => exact Walk.refl z
    | step _ e w ih => exact Walk.step ih (.inl e) w

variable [DecidableEq V] {b : V → V} {r s : V}

theorem adaptStep {G : Graph V} (hb : Legal G b) (bb : Pair b r s) (abig : 4*(L+1) ≤ a)
    (level : G.vs.length ≤ 2^L) (existsM : ∃ f, Legal G f ∧ Full f)
    (j : Nat) (far : ∀ f, Legal G f → Full f → 2*tailTime a L j+2 < cost G b f)
    (K : V → Prop) (cl : Clique G K)
    (width : 2^j*size G (fun i=>¬K i) ≤ G.vs.length) :
    ScaledSplit G a L := by
  let O := fun i=>¬K i
  let W := size G O
  have wp : 1 ≤ W := by
    by_cases kr : K r
    · by_cases ks : K s
      · obtain ⟨f,hf,pf,sm⟩ := addEdge hb b bb (cl _ _ kr ks bb.1)
        rw [base_zero] at sm
        have := far f hf pf
        omega
      · exact posSize G (A:=O) (i:=s) ks
    · exact posSize G (A:=O) (i:=r) kr
  have jl : j≤L := by
    obtain ⟨_,le,hi,_⟩ := findBin width wp level
    omega
  let T := endTime a L j
  have charge : tailTime a L j=2*(T+1)+tailTime a L (j+1) := dropStage a jl
  have floor (f : V → V) (hf : Legal G f) (fp : Full f) : 2*T < cost G b f := by
    have := far f hf fp
    omega
  have fit : T+1 ≤ 2^L := by
    obtain ⟨f,hf,pf⟩ := existsM
    have := floor f hf pf
    have := maxCost G b f
    omega
  obtain ⟨d,dist⟩ := distances G b r s T
  obtain ⟨U,w,sz,mass⟩ := bigArrival hb bb dist cl (W:=W) rfl wp
  obtain ⟨g,t,_,gl,tm,binSize,small⟩ := profileAverage G d O U abig level wp width
    (Nat.le_refl _) sz w mass ⟨r,(zeroRoot hb bb dist).1⟩
  obtain ⟨X,D,hD,reach⟩ := build hb bb dist floor existsM fit cl tm small
  by_cases good : ∀ C, (∀ i, C i → D i) → Connected G C →
      massAt G d W t ≤ 2 * size G (fun i => ¬C i)
  · exact ⟨g,_,_,_,gl,binSize,hD,good⟩
  obtain ⟨C,cd,conn,lt⟩ : ∃ C, (∀ i, C i → D i) ∧ Connected G C ∧
      2 * size G (fun i => ¬C i) < massAt G d W t := by
    apply Classical.byContradiction
    intro no
    exact good (fun S sd c => Nat.le_of_not_lt fun less => no ⟨S,sd,c,less⟩)
  have exp : ∀ x, C x → ∃ p, Exposes G r s x p ∧ cost G b p ≤ 2*t := by
    intro x cx
    have low := reach x (cd x cx)
    change t+5≤T at tm
    obtain ⟨p,hp,w,_⟩ := dist.witness x (by omega)
    exact ⟨p,hp,by omega⟩
  have smaller : 2*size G (fun i => ¬C i) < W :=
    Nat.lt_of_lt_of_le lt (Nat.min_le_right _ _)
  have nextSize : 2^(j+1) * size (enlarged G C) (fun i=>¬C i) ≤
      (enlarged G C).vs.length := by
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt smaller)) width
  have residual (p : V → V) (hp : Legal (enlarged G C) p) (fp : Full p) :
      2 * tailTime a L (j+1) + 2 < cost (enlarged G C) b p := by
    have ge (f : V → V) (hf : Legal G f) (pf : Full f) :
        2 * tailTime a L j ≤ cost G b f := by have := far f hf pf; omega
    have y := clique hb bb ge conn exp p hp fp
    change t+5≤T at tm
    change _ < cost G b p
    omega
  have b1 : Legal (enlarged G C) b :=
    ⟨hb.1, fun i => (hb.2 i).imp_right Or.inl⟩
  have ex1 : ∃ f, Legal (enlarged G C) f ∧ Full f := by
    obtain ⟨f,hf,pf⟩ := existsM
    exact ⟨f,⟨hf.1, fun i => (hf.2 i).imp_right Or.inl⟩,pf⟩
  exact restoreSplit G (adaptStep b1 bb abig level ex1 (j+1) residual C
      (fun i j ci cj n => .inr ⟨ci,cj,n⟩) nextSize)
termination_by size G (fun i=>¬K i)
decreasing_by change size G (fun i=>¬C i) < W; omega


theorem profileSplit
    (hb : Legal G b) (bb : Pair b r s) (abig : 4*(L+1) ≤ a)
    (level : G.vs.length ≤ 2^L)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (far : ∀ f, Legal G f → Full f → 2*radius a L < cost G b f) :
    ScaledSplit G a L := by
  apply adaptStep hb bb abig level existsM 0 _ (fun _=>False) (by intro i j hi; contradiction)
  · rw [Nat.pow_zero,Nat.one_mul]
    exact boundSize _ _
  · intro f hf fp
    have := far f hf fp
    have := capStages (show 1≤a by omega) L
    omega

/-- The separator at scale g. At that scale the charge in units of
vertices is u. Each cost uses the divisor floor(a/(g+1)). -/
theorem adaptiveSeparator (hb : Legal G b) (bb : Pair b r s) (abig : 4*(L+1) ≤ a)
    (level : G.vs.length ≤ 2^L)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (far : ∀ f, Legal G f → Full f → 2*radius a L < cost G b f) :
    ∃ g u X D Z, g ≤ L ∧ 2^g*u ≤ G.vs.length ∧ Partition G (a/(g+1)) u X D Z := by
  obtain ⟨g,u,X,D,gl,small,h⟩ := profileSplit hb bb abig level existsM far
  obtain ⟨Y,R,Z,ready⟩ := refineSplit h existsM
  exact ⟨g,u,Y,R,Z,gl,small,ready⟩


end
end Separator


#print axioms Separator.adaptiveSeparator
