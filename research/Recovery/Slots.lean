import Recovery.Wall

/-! A region in which each odd part receives exactly one assignment. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D X Z : V → Prop}
  {C : V → V → Prop} {a u : Nat} {b : V → V}

def users (b : V → V) (C : V → V → Prop) (z i : V) :=
  C z (b i) ∧ ¬C z i

theorem userBound {z i : V} (hb : PM G b) (sd : Stable D b)
    (inside : ∀ j, C z j → D j)
    (bd : ∀ v j, C z v → D j → G.edge v j → C z j ∨ X j)
    (h : users b C z i) : X i := by
  have edge := (hb.1.2 i).resolve_left (hb.2 i)
  have di := (sd i).mp (inside _ h.1)
  exact (bd _ i h.1 di (G.sym edge)).resolve_left h.2

theorem oneUser (hb : PM G b) {z : V}
    (odd : OddNat (size G (C z))) : 1 ≤ size G (users b C z) := by
  by_cases yes : ∃ i, users b C z i
  · obtain ⟨i,hi⟩ := yes
    exact posSize G hi
  have fit : Fits b (C z) := by
    intro i ci
    exact ⟨hb.2 i,Classical.byContradiction (fun h => yes ⟨b i,by rw [users,hb.1.1 i]; exact ⟨ci,h⟩⟩)⟩
  obtain ⟨k,eq⟩ := pairedEven G b hb.1.1 _ fit
  obtain ⟨j,e⟩ := odd
  omega

theorem usersApart (b : V → V) (dis : apart Z C) : apart Z (users b C) :=
  fun z w i hz hw hi hj => dis z w (b i) hz hw hi.1 hj.1

theorem allUsers (hb : PM G b) (dis : apart Z C)
    (odd : ∀ z, Z z → OddNat (size G (C z))) :
    size G Z ≤ size G (unionOf Z (users b C)) := by
  have y := monotoneParts G (usersApart b dis) (R:=Z) (m:=1)
    (fun _ g => g) (fun i hi => oneUser hb (odd i hi))
  simpa using y

structure Slots (G : Graph V) (D : V → Prop) (a : Nat)
    (X Z : V → Prop) (C : V → V → Prop) : Prop where
  inside : ∀ i, X i → D i
  sub : ∀ z i, Z z → C z i → D i ∧ ¬X i
  disjoint : apart Z C
  odd : ∀ z, Z z → OddNat (size G (C z))
  boundary : ∀ z i j, Z z → C z i → D j → G.edge i j → C z j ∨ X j
  equal : size G X = size G Z
  small : ∀ z, Z z → size G (C z) ≤ a

def region (X Z : V → Prop) (C : V → V → Prop) (i : V) :=
  X i ∨ unionOf Z C i

theorem Slots.subset (sl : Slots G D a X Z C) {i : V}
    (h : region X Z C i) : D i := by
  rcases h with h|⟨z,hz,hi⟩
  · exact sl.inside i h
  · exact (sl.sub z i hz hi).1

theorem Slots.toUser (sl : Slots G D a X Z C) (hb : PM G b) (sd : Stable D b)
    {i : V} (xi : X i) : unionOf Z (users b C) i := by
  have sub : ∀ j, unionOf Z (users b C) j → X j := by
    rintro j ⟨z,hz,hj⟩
    exact userBound hb sd (fun _ h => (sl.sub z _ hz h).1)
      (fun i j => sl.boundary z i j hz) hj
  by_cases yes : unionOf Z (users b C) i
  · exact yes
  have less := shrinkSize (G:=G) sub xi yes
  have many := allUsers hb sl.disjoint sl.odd
  have := sl.equal
  omega

theorem Slots.stays (sl : Slots G D a X Z C) (hb : PM G b) (sd : Stable D b) :
    Stable (region X Z C) b := by
  have fw (i : V) (hi : region X Z C i) : region X Z C (b i) := by
    rcases hi with xi|⟨z,hz,c⟩
    · obtain ⟨z,t,u⟩ := sl.toUser hb sd xi
      exact .inr ⟨z,t,u.1⟩
    have d := (sd i).mpr ((sl.sub z i hz c).1)
    have e := (hb.1.2 i).resolve_left (hb.2 i)
    rcases sl.boundary z i (b i) hz c d e with f|f
    · exact .inr ⟨z,hz,f⟩
    · exact .inl f
  intro i
  exact ⟨fun h => by simpa only [hb.1.1 i] using fw (b i) h,fw i⟩

def keep (G : Graph V) (b : V → V) (Z : V → Prop) (C : V → V → Prop)
    (a : Nat) (z : V) := Z z ∧ size G (C z) ≤ a ∧ size G (users b C z) = 1

theorem singleSizes {α : Nat} (a : Nat) (wall : Wall G D α u X Z C)
    (hb : PM G b) (sd : Stable D b) :
    let Y := keep G b Z C a
    let U := unionOf Y (users b C)
    (∀ i, U i → X i) ∧ size G U = size G Y := by
  have sub (i : V) (h : unionOf (keep G b Z C a) (users b C) i) : X i := by
    obtain ⟨z,hz,hc⟩ := h
    exact userBound hb sd (fun _ t => (wall.sub z _ hz.1 t).1)
      (fun i j => wall.boundary z i j hz.1) hc
  refine ⟨sub,?_⟩
  have dis : apart (keep G b Z C a) C :=
    fun i j w x y => wall.disjoint i j w x.1 y.1
  rw [←sumSizes G (usersApart b dis)]
  have e := selectedEq (Z:=keep G b Z C a)
      (f:=fun i => size G (users b C i)) (g:=fun _ => 1) G (fun _ h => h.2.2)
  rw [e,selectedConst,Nat.mul_one]


theorem exceptionCount (wall : Wall G D a u X Z C)
    (hb : PM G b) (sd : Stable D b) :
    size G Z + size G (fun z => Z z ∧ 1 < size G (users b C z)) ≤ size G X := by
  have sub (i : V) (h : unionOf Z (users b C) i) : X i := by
    obtain ⟨z,hz,hc⟩ := h
    exact userBound hb sd (fun _ t => (wall.sub z _ hz t).1)
      (fun i j => wall.boundary z i j hz) hc
  let d := fun i => 1 < size G (users b C i)
  have eq : selected G Z (fun i => one (d i)) = size G (fun i => Z i ∧ d i) := by
    apply changeTotal
    intro i _
    by_cases z : Z i <;> simp [z]
  have h : selected G Z (fun i => 1 + one (d i)) ≤
      selected G Z (fun i => size G (users b C i)) := by
    apply selectedLe
    intro z hz
    have := oneUser hb (wall.odd z hz)
    unfold d one
    split <;> omega
  rw [selectedAdd,eq,selectedConst,Nat.mul_one,sumSizes G (usersApart b wall.disjoint)] at h
  exact Nat.le_trans h (subSize sub)

theorem omittedSlots {α : Nat} (a : Nat) (wall : Wall G D α u X Z C)
    (hb : PM G b) :
    size G Z ≤ size G (keep G b Z C a) +
       (size G (fun i=>Z i ∧ a < size G (C i)) +
        size G (fun z=>Z z ∧ 1 < size G (users b C z))) := by
  apply Nat.le_trans (unionBound (A:=keep G b Z C a)
    (B:=fun i => (Z i ∧ a < size G (C i)) ∨ (Z i ∧ 1 < size G (users b C i))) ?_)
      (Nat.add_le_add_left (unionBound (fun _ h => h)) _)
  intro i zi
  have := oneUser hb (wall.odd i zi)
  unfold keep
  grind

def pins (b : V → V) (X U : V → Prop) (i : V) :=
  (X i ∧ ¬U i) ∨ (X (b i) ∧ ¬U (b i))

theorem pinCost {α g v : Nat} (wall : Wall G D α u X Z C) (inflate : a ≤ 2*(g+1)*α)
    (hb : PM G b) (sd : Stable D b)
    (big : size G (fun i => Z i ∧ a < size G (C i)) * a ≤ v+a) :
    let U := unionOf (keep G b Z C a) (users b C)
    a * size G (pins b X U) ≤ 60*(g+1)*u + 2*v := by
  let Y := keep G b Z C a
  let U := unionOf Y (users b C)
  let E := fun i => X i ∧ ¬ U i
  have count : size G (pins b X U) ≤ 2 * size G E := by
    have h := unionBound (G:=G) (A:=E) (B:=fun i=> E (b i)) (C:=pins b X U)
      (fun _ g => g)
    have := invSize G hb.1.1 E
    omega
  obtain ⟨sub,eq⟩ := singleSizes a wall hb sd
  have dec : size G X = size G E + size G U := by
    apply addSize
    · intro i; specialize sub i; unfold E U Y at *; grind
    · rintro i ⟨_,nu⟩; exact nu
  have subeq : size G U = size G Y := eq
  have surplus := Nat.mul_le_mul_left a (exceptionCount wall hb sd)
  have loss := Nat.mul_le_mul_left a (omittedSlots a wall hb)
  have normalize : a * size G X = a * size G E + a * size G Y :=
    by rw [←subeq,←Nat.mul_add,←dec]
  have scale : a ≤ 6*(g+1)*u := by
    have := Nat.le_trans inflate (Nat.mul_le_mul_left _ wall.scale)
    grind
  have gap : a*size G X ≤ a*size G Z + 12*(g+1)*u := by
    have diff : α*(size G X-size G Z) ≤ 6*u := by
      rw [Nat.mul_sub]; have := wall.allowance; omega
    have lim := Nat.le_trans (Nat.mul_le_mul_right (size G X-size G Z) inflate)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (2*(g+1)) diff)
    rw [Nat.mul_sub] at lim
    have eq : 2*(g+1)*(6*u)=12*(g+1)*u := by grind
    omega
  rw [Nat.mul_comm] at big
  simp only [Nat.mul_add] at surplus loss
  have calc1 : a * size G E ≤ 30*(g+1)*u+v := by
    unfold Y at normalize
    simp only [Nat.mul_assoc] at gap scale ⊢
    omega
  have bound := Nat.mul_le_mul_left a count
  rw [Nat.mul_left_comm a 2] at bound
  change a * size G (pins b X U) ≤ _
  simp only [Nat.mul_assoc] at calc1 ⊢
  omega

end
end Recovery
