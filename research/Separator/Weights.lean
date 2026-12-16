import Separator.Counts

/-! Integer weights for the two harmonic sums in the long path argument. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def dyad : Nat → Nat → Nat
  | 0, j => one (j ≤ 1)
  | l+1, j => 2 * dyad l j + one (j ≤ 2^(l+1))

theorem antitone {i j : Nat} (l : Nat) (le : i ≤ j) : dyad l j ≤ dyad l i := by
  induction l with
  | zero => simp only [dyad, one]; split <;> split <;> omega
  | succ l ih => simp only [dyad, one]; split <;> split <;> omega

theorem coverDyad {i : Nat} (l : Nat) (pos : 1 ≤ i) (le : i ≤ 2^l) :
    2^l ≤ 2*i*dyad l i := by
  induction l with
  | zero =>
    have : i = 1 := by omega
    subst i
    simp [dyad]
  | succ l ih =>
    rw [dyad,yes le,Nat.pow_succ]
    by_cases h : i ≤ 2^l
    · specialize ih h
      simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
      rw [Nat.mul_right_comm (2*i) 2]
      omega
    · exact Nat.le_trans (by omega : 2^l*2 ≤ 2*i)
        (Nat.le_mul_of_pos_right _ (by omega))

theorem weightedRanks (l : List V) (A : V → Prop) (r : V → Nat) (b L : Nat)
    (h : ∀ k, mass l (fun i => A i ∧ r i ≤ k) ≤ b*k) :
    total l (fun i => one (A i) * dyad L (r i)) ≤ b*(L+1)*2^L := by
  have inter (n : Nat) : total l (fun i => one (A i) * one (r i ≤ n)) =
      mass l (fun i => A i ∧ r i ≤ n) := by
    apply changeTotal
    intro i _
    by_cases ok : A i <;> simp [ok]
  induction L with
  | zero =>
    simp only [dyad, inter, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    simpa using h 1
  | succ L ih =>
    simp only [dyad,Nat.mul_add (one _),addTotal]
    have hx : total l (fun i => one (A i) * (2 * dyad L (r i))) =
        2 * total l (fun i => one (A i) * dyad L (r i)) := by
      rw [←mulTotal]
      apply changeTotal
      intro i _
      rw [Nat.mul_left_comm]
    rw [hx,inter]
    have := h (2^(L+1))
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 ih) this)
    rw [Nat.pow_succ]
    grind

def ball (G : Graph V) (d : V → Nat) (t : Nat) := size G (fun x => d x ≤ t)
def massAt (G : Graph V) (d : V → Nat) (W t : Nat) := min (ball G d t) W

theorem ball_mono (G : Graph V) (d : V → Nat) {t u : Nat} (h : t ≤ u) :
    ball G d t ≤ ball G d u := subSize fun _ e => Nat.le_trans e h

theorem mass_mono (G : Graph V) (d : V → Nat) (W : Nat) {t u : Nat} (h : t ≤ u) :
    massAt G d W t ≤ massAt G d W u := by
  have := ball_mono G d h
  unfold massAt
  omega

theorem vertexRanks (G : Graph V) (d : V → Nat) (A : V → Prop) (W b L : Nat)
    (pos : 1 ≤ b) (cap : size G A ≤ b*W) :
    total G.vs (fun i => one (A i) * dyad L (massAt G d W (d i))) ≤ b*(L+1)*2^L := by
  apply weightedRanks
  intro k
  by_cases wk : W ≤ k
  · apply Nat.le_trans _ (Nat.le_trans cap (Nat.mul_le_mul_left b wk))
    exact subSize (G := G) fun i hi => hi.1
  let P := fun i => A i ∧ massAt G d W (d i) ≤ k
  let levels := (G.vs.filter (fun i => decide (P i))).map d
  have incl (i : V) (h : P i) : d i ∈ levels := by
    simp only [levels,List.mem_map,List.mem_filter]
    exact ⟨i,⟨G.full i,decide_eq_true h⟩,rfl⟩
  change size G P ≤ _
  cases e : levels.max? with
  | none =>
    have nil := List.max?_eq_none_iff.mp e
    have zero : P = fun _ => False := by
      funext i
      by_cases h : P i
      · have h' := incl i h
        rw [nil] at h'
        simp at h'
      · simp [h]
    rw [zero]; simp [size,mass]
  | some m =>
    obtain ⟨em,hm⟩ := List.max?_eq_some_iff.mp e
    have size_m : ball G d m ≤ k := by
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp em
      have hp : P i := of_decide_eq_true (List.mem_filter.mp hi).2
      have h := hp.2
      rw [eq] at h
      unfold massAt at h
      omega
    have h : size G P ≤ ball G d m := subSize (fun i hi => hm _ (incl i hi))
    exact Nat.le_trans h (Nat.le_trans size_m (by simpa using Nat.mul_le_mul_right k pos))

theorem massWindow (l : List Nat) (nd : l.Nodup) (a b : Nat) :
    mass l (fun i => a ≤ i ∧ i < a+b) ≤ b := by
  induction b with
  | zero => simp [mass]
  | succ b ih =>
    have hc := totalOne nd (a+b) (fun _ => 1)
    have hl : mass l (fun j => j = a+b) ≤ 1 := by
      simp only [Nat.mul_one] at hc
      exact Nat.le_trans (Nat.le_of_eq hc) (bit _)
    apply Nat.le_trans _ (Nat.add_le_add ih hl)
    unfold mass
    rw [←addTotal]
    apply lessTotal
    intro t _
    unfold one
    split <;> split <;> split <;> omega

end
end Separator
