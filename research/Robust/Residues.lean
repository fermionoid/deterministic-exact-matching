import Robust.Cyclic

/-! Collect short changes increasing the number of attainable residues.
The width of the interval of their possible costs increases by at most r. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {d : Nat} {l h₀ v : Int}

def residues (G : Graph V) (c : Color V) (b : V → V) (W : V → Prop)
    (d : Nat) (l h₀ : Int) (x : Int) :=
  ∃ t, Realizes G c b W t ∧ l ≤ t ∧ t ≤ h₀ ∧ t%(d:Int)=x%(d:Int)

theorem residuePeriod (G : Graph V) (c : Color V) (b : V → V) (W : V → Prop)
    (d : Nat) (l h₀ : Int) : Periodic (residues G c b W d l h₀) d := by
  intro i j e
  unfold residues;rw [e]

theorem zeroResidue (hb : PM G b) (c : Color V) (W : V → Prop)
    (d : Nat) (lo : l ≤ 0) (hi : 0 ≤ h₀) : residues G c b W d l h₀ 0 :=
  ⟨0,zeroChange hb c _,lo,hi,rfl⟩

theorem shiftWidth (hb : PM G b) (dp : 0<d)
    (add : Realizes G c b A v) (dis : ∀ i, W i → ¬A i)
    (fresh : ¬Shift (residues G c b W d l h₀) v) :
    width d (residues G c b W d l h₀)+1 ≤
      width d (residues G c b (eitherPart W A) d (l+min v 0) (h₀+max v 0)) := by
  obtain ⟨i,gone,new⟩ : ∃ i, residues G c b W d l h₀ i ∧
      ¬residues G c b W d l h₀ (i+v) := by
    apply Classical.byContradiction
    intro bad
    exact fresh (fun i hi=>Classical.byContradiction (fun neg=>bad ⟨i,hi,neg⟩))
  apply addWidth dp (residuePeriod _ _ _ _ _ _ _) (residuePeriod _ _ _ _ _ _ _) _ _ new
  · rintro q ⟨t,real,low,high,eq⟩
    exact ⟨t,real.enlarge (fun _ h=>.inl h),by omega,by omega,eq⟩
  · obtain ⟨t,real,low,high,eq⟩ := gone
    refine ⟨t+v,real.add hb add dis,by omega,by omega,?_⟩
    rw [Int.add_emod,Int.add_emod i,eq]

structure Saturated (G : Graph V) (D : V → Prop) (c : Color V)
    (b : V → V) (r d : Nat) (W : V → Prop) (l h₀ : Int) : Prop where
  inside : Inside W D
  stable : Stable W b
  cost : size G W ≤ 2*r*(d-1)
  lo : l ≤ 0
  hi : 0 ≤ h₀
  cap : h₀-l ≤ ((d-1:Nat):Int)*r
  endState : NoChange G (rest D W) b c (Shift (residues G c b W d l h₀)) r

theorem growResidues (hb : PM G b) (dp : 0<d)
    (c : Color V) (D : V → Prop) (W : V → Prop) (l h₀ : Int) (k : Nat)
    (inc : Inside W D) (st : Stable W b) (cost : size G W ≤ 2*r*k)
    (lo : l ≤ 0) (hi : 0 ≤ h₀) (cap : h₀-l ≤ (k:Int)*r)
    (many : k+1 ≤ width d (residues G c b W d l h₀)) :
    ∃ S a b₁, Saturated G D c b r d S a b₁ := by
  let Z := residues G c b W d l h₀
  have few : k<d := Nat.lt_of_succ_le (Nat.le_trans many (widthCeiling _ _))
  by_cases step : ∃ p, PM G p ∧ Outside b p (rest D W) ∧ Short G b p r ∧ ¬Shift Z (change G c b p)
  case neg =>
    have u : k≤d-1 := by omega
    refine ⟨W,l,h₀,inc,st,Nat.le_trans cost (Nat.mul_le_mul_left _ u),lo,hi,?_,?_⟩
    · exact Int.le_trans cap (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    · intro p hp po little
      exact Classical.byContradiction fun n=>step ⟨p,hp,po,little,n⟩
  obtain ⟨p,hp,po,little,fresh⟩ := step
  let v := change G c b p
  have get : Realizes G c b (diff b p) v := ⟨p,hp,atDiff _ _,rfl⟩
  obtain ⟨sub,dis⟩ := shortStep po
  have w := shiftWidth hb dp get dis fresh
  have tv : v.natAbs ≤ r := changedAbove hb hp c little
  refine growResidues hb dp c D (eitherPart W (diff b p)) (l+min v 0)
    (h₀+max v 0) (k+1) (fun i h=>h.elim (inc i) (sub i))
    (stableExtend st hb hp) ?_ (by omega) (by omega) ?_ (Nat.le_trans (Nat.succ_le_succ many) w)
  · rw [Nat.mul_succ]
    exact Nat.le_trans (eitherCount _ _ _) (Nat.add_le_add cost little)
  · rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega
termination_by d-k

theorem secondReserve (hb : PM G b) (dp : 0<d) (c : Color V) (D : V → Prop) (r : Nat) :
    ∃ S a b₁, Saturated G D c b r d S a b₁ :=
  growResidues hb dp c D (fun _=>False) 0 0 0 (by intro; simp) (by intro; rfl)
    (by simp [size,mass]) (by omega) (by omega) (by simp)
    (widthFloor dp (zeroResidue hb c _ _ (by omega) (by omega)))

end
end Robust
