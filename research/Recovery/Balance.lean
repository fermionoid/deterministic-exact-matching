import Separator.Weights

/-! A balancing argument for disjoint switches of opposite signed gains. -/
namespace Recovery
open Separator
noncomputable section

def Bounded (p : Nat) (A : List Nat) := ∀ a, a ∈ A → 0 < a ∧ a ≤ p

def Unbalanced (A B : List Nat) :=
  ∀ U V : List Nat, U.Sublist A → V.Sublist B → U.sum = V.sum → U.sum = 0

def Avoids (A B : List Nat) (k : Nat) (H : List Nat) :=
  ∀ j, j ∈ H → ∀ U V : List Nat, U.Sublist A → V.Sublist B → k + U.sum ≠ j + V.sum

def low (q : Nat) (i : Nat) := i < q
def high (p q : Nat) (i : Nat) := q ≤ i ∧ i < q+p

theorem cannotAvoid {p q : Nat}
    (A B : List Nat) (k : Nat) (H : List Nat)
    (ab : Bounded p A) (bb : Bounded q B) (bound : k < q+p)
    (fresh : H.Nodup) (ap : A.length + mass H (low q) ≥ q)
    (bp : B.length + mass H (high p q) ≥ p)
    (uniq : Unbalanced A B) (avoid : Avoids A B k H) : False := by
  have new : k ∉ H := fun h => avoid k h [] [] (List.nil_sublist _) (List.nil_sublist _) rfl
  have next := List.nodup_cons.mpr ⟨new,fresh⟩
  by_cases go : k < q
  · have left : mass (k::H) (low q) = mass H (low q) + 1 := by
      simp [mass,low,go,Nat.add_comm]
    have right : mass (k::H) (high p q) = mass H (high p q) := by
      simp [mass,high,Nat.not_le_of_gt go]
    cases A with
    | nil =>
      have large : mass (k::H) (low q) ≤ q := by
        simpa [low,mass] using massWindow _ next 0 q
      simp at ap
      omega
    | cons a A =>
      obtain ⟨pos,cap⟩ := ab a (by simp)
      rw [List.length_cons] at ap
      apply cannotAvoid (p:=p) (q:=q) A B (k+a) (k::H)
        (fun i hi => ab i (by simp [hi])) bb (by omega) next (by omega) (by omega)
      · exact fun U V ua vb => uniq U V (ua.cons a) vb
      · intro j hj U V ua vb eq
        rcases List.mem_cons.mp hj with h|h
        · have w : (a::U).sum = V.sum := by rw [List.sum_cons]; omega
          have := uniq (a::U) V (ua.cons_cons a) vb w
          rw [List.sum_cons] at this
          omega
        · apply avoid j h (a::U) V (ua.cons_cons a) vb
          rw [List.sum_cons]; omega
  · have left : mass (k::H) (low q) = mass H (low q) := by
      simp [mass,low,go]
    have right : mass (k::H) (high p q) = mass H (high p q) + 1 := by
      have h : high p q k := ⟨Nat.le_of_not_gt go,bound⟩
      rw [mass,consTotal,yes h]; unfold mass; omega
    cases B with
    | nil =>
      have large : mass (k::H) (high p q) ≤ p := massWindow _ next q p
      simp at bp
      omega
    | cons b B =>
      obtain ⟨pos,cap⟩ := bb b (by simp)
      rw [List.length_cons] at bp
      apply cannotAvoid (p:=p) (q:=q) A B (k-b) (k::H)
        ab (fun i hi => bb i (by simp [hi])) (by omega) next (by omega) (by omega)
      · exact fun U V ua vb => uniq U V ua (vb.cons b)
      · intro j hj U V ua vb eq
        rcases List.mem_cons.mp hj with h|h
        · have w : U.sum = (b::V).sum := by rw [List.sum_cons]; omega
          have := uniq U (b::V) ua (vb.cons_cons b) w
          rw [List.sum_cons] at w
          omega
        · apply avoid j h U (b::V) ua (vb.cons_cons b)
          rw [List.sum_cons]; omega
termination_by A.length + B.length

theorem balance {p q : Nat} {A B : List Nat} (pp : p ≥ 1)
    (a : Bounded p A) (b : Bounded q B)
    (na : A.length ≥ q) (nb : B.length ≥ p) :
    ∃ U V : List Nat, U.Sublist A ∧ V.Sublist B ∧ U.sum = V.sum ∧ U.sum > 0 := by
  apply Classical.byContradiction
  intro bad
  refine cannotAvoid A B (q-1) [] a b (by omega) (by simp) (by omega)
    (by omega) ?_ (by intro j h; simp at h)
  intro U V ua vb eq
  exact Nat.eq_zero_of_not_pos (fun h => bad ⟨U,V,ua,vb,eq,h⟩)

end
end Recovery
