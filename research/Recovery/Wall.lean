import Recovery.Objectives
import Separator.Adaptive

/-! Counting the exceptions at a partition into odd parts. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical

variable {V : Type} {G : Graph V} {D X R Z : V → Prop}
  {C : V → V → Prop} {a u : Nat}

def unionOf (Z : V → Prop) (C : V → V → Prop) (i : V) := ∃ z, Z z ∧ C z i

def apart (Z : V → Prop) (C : V → V → Prop) :=
  ∀ z w i, Z z → Z w → C z i → C w i → z = w

/-- Work in an active vertex set D. Each remaining edge out of an odd
component leads to X. The allowance for two extra vertices in X has
already been taken into account. -/
structure Wall (G : Graph V) (D : V → Prop) (a u : Nat)
    (X Z : V → Prop) (C : V → V → Prop) : Prop where
  inside : ∀ i, X i → D i
  sub : ∀ z i, Z z → C z i → D i ∧ ¬X i
  disjoint : apart Z C
  odd : ∀ z, Z z → OddNat (size G (C z))
  boundary : ∀ z i j, Z z → C z i → D j → G.edge i j → C z j ∨ X j
  order : u ≤ size G D
  volume : u ≤ size G (fun i => X i ∨ unionOf Z C i)
  balance : ∀ z, Z z → u ≤ 2 * size G (fun j => D j ∧ ¬C z j)
  scale : a ≤ 3*u
  allowance : a * size G X ≤ a * size G Z + 6*u

def selected (G : Graph V) (Z : V → Prop) (f : V → Nat) :=
  total G.vs (fun i => one (Z i) * f i)

theorem selectedAdd (G : Graph V) (Z : V → Prop) (f g : V → Nat) :
    selected G Z (fun i => f i + g i) = selected G Z f + selected G Z g := by
  simp only [selected,Nat.mul_add,addTotal]

theorem selectedConst (G : Graph V) (Z : V → Prop) (c : Nat) :
    selected G Z (fun _ => c) = size G Z * c := totalMul _ _ _

theorem selectedLe {Z : V → Prop} {f g : V → Nat} (G : Graph V)
    (h : ∀ i, Z i → f i ≤ g i) : selected G Z f ≤ selected G Z g := by
  apply lessTotal
  intro i _
  by_cases z : Z i
  · exact Nat.mul_le_mul_left _ (h i z)
  · simp [z]

theorem selectedEq {Z : V → Prop} {f g : V → Nat} (G : Graph V)
    (h : ∀ i, Z i → f i = g i) : selected G Z f = selected G Z g :=
  Nat.le_antisymm (selectedLe G (fun i z => Nat.le_of_eq (h i z)))
    (selectedLe G (fun i z => Nat.le_of_eq (h i z).symm))

theorem sumSizes (G : Graph V) (dis : apart Z C) :
    selected G Z (fun z => size G (C z)) = size G (unionOf Z C) := by
  unfold selected size mass
  simp only [←mulTotal]
  rw [swapTotal G.vs G.vs (fun z i => one (Z z) * one (C z i))]
  apply changeTotal
  intro i _
  by_cases h : unionOf Z C i
  · rw [yes h]
    obtain ⟨z,zz,ci⟩ := h
    rw [←singleton G z]
    apply changeTotal
    intro j _
    by_cases e : j=z
    · subst j; simp [zz,ci]
    · by_cases t : Z j
      · have g : ¬C j i := fun c => e (dis j z i t zz c ci)
        simp [e,g]
      · simp [e,t]
  · rw [no h]
    have zz : (fun z => one (Z z)*one (C z i)) = fun _ => 0 := by
      funext z
      by_cases t : Z z
      · have k : ¬C z i := fun g => h ⟨z,t,g⟩
        simp [k]
      · simp [t]
    rw [zz]; simp

theorem monotoneParts (G : Graph V) (dis : apart Z C) (sub : ∀ i, R i → Z i)
    {m : Nat} (big : ∀ i, R i → m ≤ size G (C i)) :
    size G R * m ≤ size G (unionOf R C) := by
  have h : apart R C := fun x y i hx hy =>
    dis x y i (sub x hx) (sub y hy)
  rw [←sumSizes G h,←selectedConst]
  exact selectedLe G big

/-- The budget can account for all cells except possibly one largest cell. -/
theorem amplify {α : Nat} (a : Nat) (wall : Wall G D α u X Z C) :
    ∃ v, u ≤ v ∧ Wall G D α v X Z C ∧
      size G (fun i => Z i ∧ a < size G (C i)) * a ≤ v + a := by
  let B := fun i => Z i ∧ a < size G (C i)
  let H := fun i => X i ∨ unionOf Z C i
  let v := size G H
  have sub (i : V) (hi : H i) : D i := by
    rcases hi with h|⟨z,zz,hz⟩
    · exact wall.inside i h
    · exact (wall.sub z i zz hz).1
  have vol : u ≤ v := wall.volume
  have sizeH : v ≤ size G D := subSize sub
  have scale (t : Nat) (le : u ≤ t) (tv : t ≤ v)
      (bal : ∀ i, Z i → t ≤ 2*size G (fun j => D j ∧ ¬C i j)) :
      Wall G D α t X Z C :=
    ⟨wall.inside,wall.sub,wall.disjoint,wall.odd,wall.boundary,Nat.le_trans tv sizeH,
     tv,bal,Nat.le_trans wall.scale (by omega),Nat.le_trans wall.allowance (by omega)⟩
  by_cases ok : ∃ w, Z w ∧ 2*size G (fun i => D i ∧ ¬C w i) < v
  · obtain ⟨w,zw,small⟩ := ok
    let T := fun i => Z i ∧ 2*size G (fun j => D j ∧ ¬C i j) < v
    have unique {i : V} (hi : T i) : i=w := by
      by_cases e : i=w
      · exact e
      have sub' : size G D ≤ size G (fun j => D j ∧ ¬C w j) +
          size G (fun j => D j ∧ ¬C i j) := by
        apply unionBound
        intro j dj
        by_cases s : C i j
        · exact .inl ⟨dj,fun h => e (wall.disjoint i w j hi.1 zw s h)⟩
        · exact .inr ⟨dj,s⟩
      have := hi.2
      omega
    let t := 2*size G (fun j=> D j ∧ ¬C w j)
    have all (i : V) (zi : Z i) : t ≤ 2*size G (fun j => D j ∧ ¬C i j) := by
      by_cases e : i=w
      · rw [e]; exact Nat.le_refl _
      · have h : ¬T i := fun g => e (unique g)
        unfold T at h
        unfold t
        have := Nat.le_of_not_gt (fun l => h ⟨zi,l⟩)
        omega
    refine ⟨t,wall.balance w zw,scale _ (wall.balance w zw) (Nat.le_of_lt small) all,?_⟩
    let R := fun i => B i ∧ i≠w
    have low := monotoneParts G wall.disjoint (R:=R) (fun i hi => hi.1.1)
      (m:=a) (fun i hi => Nat.le_of_lt hi.1.2)
    have bound : size G (unionOf R C) ≤ size G (fun j => D j ∧ ¬C w j) := by
      apply subSize
      rintro j ⟨i,hi,c⟩
      exact ⟨(wall.sub i j hi.1.1 c).1,fun h=>hi.2 (wall.disjoint i w j hi.1.1 zw c h)⟩
    have cnt : size G B ≤ size G R + 1 := by
      rw [←singleton G w]
      apply unionBound
      unfold R; grind
    have final := Nat.mul_le_mul_right a cnt
    rw [Nat.add_mul,Nat.one_mul] at final
    change size G B * a ≤ t+a
    unfold t
    omega
  · have bal (i : V) (zi : Z i) : v ≤ 2*size G (fun j => D j ∧ ¬C i j) :=
      Nat.le_of_not_gt (fun e => ok ⟨i,zi,e⟩)
    refine ⟨v,vol,scale _ vol (Nat.le_refl _) bal,?_⟩
    have low := monotoneParts G wall.disjoint (R:=B) (fun i hi => hi.1) (m:=a)
      (fun i hi => Nat.le_of_lt hi.2)
    have hi : size G (unionOf B C) ≤ v := by
      apply subSize
      rintro j ⟨i,z,g⟩
      exact .inr ⟨i,z.1,g⟩
    change size G B * a ≤ _
    omega

end
end Recovery
