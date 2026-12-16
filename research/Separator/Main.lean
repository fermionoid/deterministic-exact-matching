import Separator.Layer

/-!
# A separator from a matching with two holes

The conclusion uses matching deficiency before applying Tutte–Berge. It
bounds the number of vertices exposed inside D by **every** matching.
All finite counts and all estimates in this module use natural numbers.
-/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def Connected (G : Graph V) (C : V → Prop) :=
  ∀ x y, C x → C y → Walk G C x y

structure Split (G : Graph V) (a u : Nat) (X D : V → Prop) : Prop extends
    Layer G a u X D where
  balance : ∀ C, (∀ i, C i → D i) → Connected G C →
    u ≤ 2 * size G (fun i => ¬C i)

def HasSplit (G : Graph V) (a : Nat) : Prop := ∃ u X D, Split G a u X D

theorem inheritSplit (G : Graph V) {K : V → Prop} {a : Nat}
    (child : HasSplit (enlarged G K) a) : HasSplit G a := by
  obtain ⟨u,X,D,h⟩ := child
  refine ⟨u,X,D,⟨⟨h.separate,?_,h.order,h.reach,h.nontrivial,?_⟩,?_⟩⟩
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

def threshold (a L : Nat) := 4*(L+1)*(timeCap a L+1)
def need (T k : Nat) := (2*k+1)*(T+1)

variable [DecidableEq V]

theorem stepDown {G : Graph V} {b : V → V} {r s : V} {a L k : Nat}
    (hb : Legal G b) (bb : Pair b r s) (abig : 4 ≤ a) (lpos : 1 ≤ L)
    (level : G.vs.length ≤ 2^L)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (far : ∀ f, Legal G f → Full f → 2 * need (timeCap a L) k ≤ cost G b f)
    (K : V → Prop) (cl : Clique G K)
    (width : size G (fun i => ¬ K i) < 2^k) :
    HasSplit G a := by
  let T := timeCap a L
  have fargo (f : V → V) (hf : Legal G f) (pf : Full f) := far f hf pf
  have large : T ≥ 10 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 256) abig)
        lpos) lpos
    exact Nat.le_trans (by decide) h
  have lower : T < need (timeCap a L) k := by
    have le := Nat.mul_le_mul_right (T+1) (by omega : 1 ≤ 2*k+1)
    change T < (2*k+1)*(T+1)
    omega
  have floor (p : V → V) (hp : Legal G p) (fp : Full p) : 2*T < cost G b p := by
    have := fargo p hp fp
    omega
  let O := fun i => ¬K i
  let W := size G O
  have wp : 1 ≤ W := by
    by_cases kr : K r
    · by_cases ks : K s
      · obtain ⟨f,hf,pf,sm⟩ := addEdge hb b bb (cl _ _ kr ks bb.1)
        rw [base_zero] at sm
        have := floor f hf pf
        omega
      · exact posSize G (A:=O) (i:=s) ks
    · exact posSize G (A:=O) (i:=r) kr
  have fit : T+1 ≤ 2^L := by
    obtain ⟨f,hf,pf⟩ := existsM
    have := floor f hf pf
    have := maxCost G b f
    omega
  obtain ⟨d,dist⟩ := distances G b r s T
  obtain ⟨U,j,sz,mass⟩ := bigArrival hb bb dist cl (W:=W) rfl wp
  obtain ⟨t,tm,small⟩ := averaging G d O U abig lpos level wp (Nat.le_refl W) sz
      j mass ⟨r,(zeroRoot hb bb dist).1⟩
  obtain ⟨X,D,hD,reach⟩ := build hb bb dist floor existsM fit cl tm small
  by_cases good : ∀ C, (∀ i, C i → D i) → Connected G C →
      massAt G d W t ≤ 2 * size G (fun i => ¬C i)
  · exact ⟨_,_,_,hD,good⟩
  obtain ⟨C,cd,conn,lt⟩ : ∃ C, (∀ i, C i → D i) ∧ Connected G C ∧
      2 * size G (fun i => ¬C i) < massAt G d W t := by
    apply Classical.byContradiction
    intro no
    exact good (fun S sd c => Nat.le_of_not_lt fun less => no ⟨S,sd,c,less⟩)
  have exp : ∀ x, C x → ∃ p, Exposes G r s x p ∧ cost G b p ≤ 2*t := by
    intro x cx
    have low := reach x (cd x cx)
    obtain ⟨p,hp,w,_⟩ := dist.witness x (by omega)
    exact ⟨p,hp,by omega⟩
  have smaller : 2*size G (fun i => ¬C i) < W :=
    Nat.lt_of_lt_of_le lt (Nat.min_le_right _ _)
  cases k with
  | zero =>
    have : W < 1 := width
    omega
  | succ k =>
    have tiny : size (enlarged G C) (fun i => ¬ C i) < 2^k := by
      change size G _ < _
      change W < 2^(k+1) at width
      rw [Nat.pow_succ] at width
      omega
    have residual (p : V → V) (hp : Legal (enlarged G C) p) (fp : Full p) :
        2 * need (timeCap a L) k ≤ cost (enlarged G C) b p := by
      have y := clique hb bb far conn exp p hp fp
      have difference : need (timeCap a L) (k+1) =
          need (timeCap a L) k + 2*(T+1) := by unfold need T; grind
      change _ ≤ cost G b p
      omega
    have b1 : Legal (enlarged G C) b :=
      ⟨hb.1, fun i => (hb.2 i).imp_right Or.inl⟩
    have ex1 : ∃ f, Legal (enlarged G C) f ∧ Full f := by
      obtain ⟨f,hf,pf⟩ := existsM
      exact ⟨f,⟨hf.1, fun i => (hf.2 i).imp_right Or.inl⟩,pf⟩
    exact inheritSplit G (stepDown b1 bb abig lpos level ex1 residual C
      (fun i j ci cj n => .inr ⟨ci,cj,n⟩) tiny)
termination_by k

/-- A graph with a distant perfect matching completion has a sparse
separator in the deficiency formulation. -/
theorem longAugmentation {G : Graph V} {b : V → V} {r s : V} {a L : Nat}
    (hb : Legal G b) (bb : Pair b r s) (abig : 4 ≤ a) (lpos : 1 ≤ L)
    (level : G.vs.length ≤ 2^L)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (far : ∀ f, Legal G f → Full f → 2 * threshold a L < cost G b f) :
    HasSplit G a := by
  have bound : need (timeCap a L) (L+1) ≤ threshold a L := by
    unfold need threshold
    exact Nat.mul_le_mul_right _ (by omega)
  refine stepDown (k:=L+1) hb bb abig lpos level existsM ?_ (fun _ => False)
    (by intro i j hi; contradiction) ?_
  · intro f hf pf
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (Nat.le_of_lt (far f hf pf))
  · rw [Nat.pow_succ]
    have := boundSize G (fun i => ¬ False)
    have positive : 0 < 2^L := Nat.pow_pos (by decide)
    omega

end
end Separator

#print axioms Separator.longAugmentation
