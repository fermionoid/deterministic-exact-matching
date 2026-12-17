import Std

/- The bisection in block_counts.py, on fixed-parity subsequences.
   Assumption: at each index an integer affine form attains the value
   and lower-bounds the whole subsequence, as supplied by deficiency.md.
   The graph identity and the Python implementation are outside this proof. -/

namespace CountLine

def Supported (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ x, x ≤ n → ∃ a b : Int, (f x : Int) = a * x + b ∧
    ∀ y, y ≤ n → a * y + b ≤ (f y : Int)

variable {f : Nat → Nat} {n : Nat}

private theorem right_bound (h : Supported f n) (m j : Nat)
    (up : f m ≤ f (m + 1)) (mj : m + 1 ≤ j) (jn : j ≤ n) :
    f m ≤ f j := by
  obtain ⟨a, b, atNext, lower⟩ := h (m + 1) (by omega)
  have prev := lower m (by omega)
  have step := atNext
  simp only [Int.natCast_add, Int.cast_ofNat_Int, Int.mul_add, Int.mul_one] at step
  have pos : 0 ≤ a := by omega
  have mono := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr mj) pos
  have last := lower j jn
  omega

private theorem left_bound (h : Supported f n) (m j : Nat)
    (down : ¬f m ≤ f (m + 1)) (jm : j ≤ m) (mn : m + 1 ≤ n) :
    f (m + 1) ≤ f j := by
  obtain ⟨a, b, atMid, lower⟩ := h m (by omega)
  have step := lower (m + 1) mn
  simp only [Int.natCast_add, Int.cast_ofNat_Int, Int.mul_add, Int.mul_one] at step
  have neg : a ≤ 0 := by omega
  have mono := Int.mul_le_mul_of_nonpos_left neg (Int.ofNat_le.mpr jm)
  have last := lower j (by omega)
  omega

def best (f : Nat → Nat) (l r : Nat) : Nat :=
  if l < r then
    let m := (l + r) / 2
    if f m = 0 then m
    else if f m ≤ f (m + 1) then best f l m
    else best f (m + 1) r
  else l
termination_by r - l
decreasing_by all_goals omega

def Minimizes (f : Nat → Nat) (l r z : Nat) : Prop :=
  l ≤ z ∧ z ≤ r ∧ ∀ j, l ≤ j → j ≤ r → f z ≤ f j

theorem best_spec (h : Supported f n) (l r : Nat) (lr : l ≤ r) (rn : r ≤ n) :
    Minimizes f l r (best f l r) := by
  rw [best]
  split
  · let m := (l + r) / 2
    have lm : l ≤ m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    dsimp only
    split
    · exact ⟨lm, by omega, fun j _ _ => by omega⟩
    · split
      · rename_i up
        obtain ⟨lo, hi, opt⟩ := best_spec h l m lm (by omega)
        refine ⟨lo, Nat.le_trans hi (Nat.le_of_lt mr), fun j lj jr => ?_⟩
        by_cases jm : j ≤ m
        · exact opt j lj jm
        · exact Nat.le_trans (opt m lm (Nat.le_refl _))
            (right_bound h m j up (by omega) (by omega))
      · rename_i down
        obtain ⟨lo, hi, opt⟩ := best_spec h (m + 1) r mr rn
        refine ⟨Nat.le_trans (Nat.le_trans lm (Nat.le_succ m)) lo, hi, fun j lj jr => ?_⟩
        by_cases mj : m + 1 ≤ j
        · exact opt j mj jr
        · exact Nat.le_trans (opt (m + 1) (Nat.le_refl _) mr)
            (left_bound h m j down (by omega) (by omega))
  · refine ⟨Nat.le_refl _, lr, fun j lj jr => ?_⟩
    have : j = l := by omega
    exact this ▸ Nat.le_refl _
termination_by r - l
decreasing_by all_goals omega

theorem zero_iff (h : Supported f n) :
    f (best f 0 n) = 0 ↔ ∃ j, j ≤ n ∧ f j = 0 := by
  obtain ⟨_, hi, opt⟩ := best_spec h 0 n (Nat.zero_le n) (Nat.le_refl _)
  constructor
  · exact fun hz => ⟨_, hi, hz⟩
  · rintro ⟨j, hj, hz⟩
    have := opt j (Nat.zero_le _) hj
    omega

/-- The odd subsequence is queried only when it is nonempty.
    Here n is the last index of the full progression. -/
theorem split_zero_iff
    (he : Supported (fun j => f (2*j)) (n/2))
    (ho : 0 < n → Supported (fun j => f (2*j+1)) ((n-1)/2)) :
    (f (2 * best (fun j => f (2*j)) 0 (n/2)) = 0 ∨
      (0 < n ∧ f (2 * best (fun j => f (2*j+1)) 0 ((n-1)/2) + 1) = 0)) ↔
      ∃ j, j ≤ n ∧ f j = 0 := by
  constructor
  · rintro (even | ⟨pos, odd⟩)
    · obtain ⟨j, hj, hz⟩ := (zero_iff he).mp even
      exact ⟨2*j, by omega, hz⟩
    · obtain ⟨j, hj, hz⟩ := (zero_iff (ho pos)).mp odd
      exact ⟨2*j+1, by omega, hz⟩
  · rintro ⟨j, hj, hz⟩
    by_cases even : j % 2 = 0
    · left
      apply (zero_iff he).mpr
      refine ⟨j/2, by omega, ?_⟩
      have eq : 2*(j/2) = j := by omega
      exact congrArg f eq |>.trans hz
    · right
      have pos : 0 < n := by omega
      refine ⟨pos, (zero_iff (ho pos)).mpr ⟨j/2, by omega, ?_⟩⟩
      have eq : 2*(j/2)+1 = j := by omega
      exact congrArg f eq |>.trans hz

end CountLine
