import Recovery.Slots

/-! Fixing the exceptional pairs leaves independently supported components. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D X Z : V → Prop}
  {C : V → V → Prop} {a u : Nat} {b : V → V}

def rest (D S : V → Prop) (i : V) := D i ∧ ¬S i

theorem restStable {D S : V → Prop} (h : Stable D b) (k : Stable S b) :
    Stable (rest D S) b := fun i => and_congr (h i) (not_congr (k i))

theorem pinStable {U : V → Prop} (hb : PM G b) : Stable (pins b X U) b := by
  intro i
  unfold pins
  rw [hb.1.1 i,or_comm]

theorem pinInside {U : V → Prop} (wall : Wall G D a u X Z C)
    (sd : Stable D b) {i : V} (pi : pins b X U i) : D i := by
  rcases pi with h|h
  · exact wall.inside i h.1
  · exact (sd i).mp (wall.inside _ h.1)

theorem surviving {α : Nat} (a : Nat) (wall : Wall G D α u X Z C)
    (hb : PM G b) (sd : Stable D b) :
    let Y := keep G b Z C a
    let U := unionOf Y (users b C)
    let P := pins b X U
    Slots G (rest D P) a U Y C := by
  intro Y U P
  obtain ⟨sub,count⟩ := singleSizes a wall hb sd
  have ux : ∀ i, U i → X i := sub
  have inv := hb.1.1
  unfold CliqueCompletion.Inv at inv
  refine ⟨?_,?_,?_,?_,?_,count,?_⟩
  · intro i h
    have xi := ux i h
    obtain ⟨z,hz,hc⟩ := h
    have nx := (wall.sub z _ hz.1 hc.1).2
    exact ⟨wall.inside _ xi,fun v =>
      v.elim (fun k=>k.2 ⟨z,hz,hc⟩) (fun k => nx k.1)⟩
  · intro z i hz ci
    obtain ⟨di,nx⟩ := wall.sub z i hz.1 ci
    refine ⟨⟨di,?_⟩,mt (ux i) nx⟩
    rintro (hit|hit)
    · exact nx hit.1
    · apply hit.2
      refine ⟨z,hz,by rwa [inv i],?_⟩
      intro bad
      exact (wall.sub z (b i) hz.1 bad).2 hit.1
  · exact fun i j v zi zj => wall.disjoint i j v zi.1 zj.1
  · exact fun z hz => wall.odd z hz.1
  · intro z i j hz ci dj e
    rcases wall.boundary z i j hz.1 ci dj.1 e with h|h
    · exact .inl h
    · exact .inr (Classical.byContradiction (fun nu => dj.2 (.inl ⟨h,nu⟩)))
  · exact fun i hi => hi.2.1

theorem avoidOutside (wall : Wall G D a u X Z C)
    {F : V → Prop} (con : Connected G F) (sub : ∀ i, F i → D i ∧ ¬X i) :
    2 * size G F + u ≤ 2 * size G D := by
  by_cases meet : ∃ z x, Z z ∧ F x ∧ C z x
  · obtain ⟨z,x,hz,fx,cx⟩ := meet
    have contained : ∀ i, F i → C z i := by
      intro i fi
      have path := con x i fx fi
      clear fi
      induction path with
      | refl _ => exact cx
      | @step j k old e g ih =>
        exact (wall.boundary z j k hz ih (sub _ g).1 e).resolve_right (sub _ g).2
    have l : size G F ≤ size G (fun i=> D i ∧ C z i) :=
      subSize (fun i h => ⟨(sub i h).1, contained i h⟩)
    have := splitSize G D (C z)
    have := wall.balance z hz
    omega
  · let A := fun i => X i ∨ unionOf Z C i
    have inv (i : V) (hi : A i) : D i := by
      rcases hi with hi|⟨z,hz,h⟩
      · exact wall.inside i hi
      · exact (wall.sub z i hz h).1
    have s : size G A ≤ size G (fun i => D i ∧ ¬F i) := by
      apply subSize
      intro i h
      refine ⟨inv i h,?_⟩
      intro fi
      rcases h with h|⟨z,hz,c⟩
      · exact (sub i fi).2 h
      · exact meet ⟨z,i,hz,fi,c⟩
    have lim : u ≤ size G A := wall.volume
    have := splitSize G D F
    have g : size G F ≤ size G (fun i => D i ∧ F i) :=
      subSize (fun i h => ⟨(sub _ h).1,h⟩)
    omega

structure PinSplit (G : Graph V) (D : V → Prop) (a : Nat) (b : V → V)
    (u : Nat) (P X Z : V → Prop) (C : V → V → Prop) : Prop where
  support : ∀ i, P i → D i
  fixed : Stable P b
  price : ∀ k z, u ≤ 2*z → size G D ≤ 2^k*z → a * size G P ≤ 192*(k+1)*z
  positive : 0 < u
  order : u ≤ size G D
  solve : Slots G (rest D P) a X Z C
  limit : ∀ F, Connected G F → (∀ i, F i → rest (rest D P) (region X Z C) i) →
      2 * size G F + u ≤ 2 * size G D

def CanSplit (G : Graph V) (D : V → Prop) (a : Nat) (b : V → V) : Prop :=
  ∃ u P X Z C, PinSplit G D a b u P X Z C

theorem scaleCost {g k z u : Nat} (width : 2^g*u ≤ 2^k*z) (pay : u ≤ 2*z) :
    (g+1)*u ≤ 3*(k+1)*z := by
  by_cases h : g≤k
  · have := Nat.mul_le_mul (Nat.succ_le_succ h) pay
    grind
  have extra : (g-k)*u ≤ z := by
    have step : 2^k*(2^(g-k)*u) ≤ 2^k*z := by
      rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_cancel' (by omega)]
      exact width
    have lim := Nat.le_of_mul_le_mul_left step (Nat.two_pow_pos _)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)) lim
  have one := Nat.mul_le_mul_left (k+1) pay
  have eq : (g+1)*u = (k+1)*u+(g-k)*u := by rw [←Nat.add_mul]; congr 1; omega
  grind

theorem pinning {α g : Nat} (wall : Wall G D α u X Z C)
    (pos : 0<α) (inflate : a ≤ 2*(g+1)*α) (width : 2^g*u ≤ size G D)
    (hb : PM G b) (sd : Stable D b) : CanSplit G D a b := by
  obtain ⟨j,le,H,big⟩ := amplify a wall
  let Y := keep G b Z C a
  let U := unionOf Y (users b C)
  let P := pins b X U
  have price : a*size G P ≤ 60*(g+1)*u + 2*j := pinCost wall inflate hb sd big
  refine ⟨j,P,U,Y,C,(fun _ hi=>pinInside H sd hi),pinStable hb,?_,
    by have := H.scale; omega,H.order,surviving a H hb sd,?_⟩
  · intro k z small sizeD
    have lim := scaleCost (Nat.le_trans width sizeD) (Nat.le_trans le small)
    have p := Nat.le_mul_of_pos_left z (by omega : 0<k+1)
    simp only [Nat.mul_assoc] at price lim ⊢
    omega
  intro F con sub
  apply avoidOutside H con
  intro i fi
  have hi := sub i fi
  refine ⟨hi.1.1,?_⟩
  intro xi
  have nui : ¬U i := fun h => hi.2 (.inl h)
  exact hi.1.2 (.inl ⟨xi,nui⟩)

end
end Recovery

#print axioms Recovery.pinning
