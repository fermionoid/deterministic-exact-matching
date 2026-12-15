import Init

/-!
The even-length test in the Birkhoff graph argument.
Research draft awaiting independent review. Checked with Lean 4.37.0.
Only Init is used. See even-cycle.md for the scope and hypotheses.
Start at finite_obstruction for the finite certificate and at
positive_tail for the individual limit statement.
-/
namespace EvenCycle

def correction (j : Nat) : Rat :=
  (-1:Rat)^j * (2*(j:Rat)-1) / 3^(j+2)

def w (j : Nat) : Rat := 2*(j:Rat) + 1 + correction j

theorem linear_bound (j : Nat) : 2*(j:Rat)+1 ≤ 3^j := by
  induction j with
  | zero => grind
  | succ j ih => rw [Rat.pow_succ, Rat.natCast_add]; grind

theorem parity (j : Nat) : (-1:Rat)^j = 1 ∨ (-1:Rat)^j = -1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Rat.pow_succ]; grind

theorem correction_bound (j : Nat) :
    -(1/2:Rat) < correction j ∧ correction j < 1/2 := by
  have d : (0:Rat) < 3^(j+2) := Rat.pow_pos (by decide)
  unfold correction
  rw [Rat.lt_div_iff d, Rat.div_lt_iff d, Rat.pow_succ, Rat.pow_succ]
  have h := linear_bound j
  rcases parity j with h' | h' <;> rw [h'] <;> grind

theorem w_zero : w 0 = 8/9 := by decide +kernel

theorem w_pos (j : Nat) : 0 < w j := by
  have h := correction_bound j
  unfold w
  grind

theorem w_gap (j : Nat) : w j + 1 < w (j+1) := by
  have h := correction_bound j
  have h' := correction_bound (j+1)
  unfold w
  rw [Rat.natCast_add]
  grind

/-- Epsilon definition for limits of rational sequences with a rational limit. -/
def Tends (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ e : Rat, 0 < e → ∃ N, ∀ n ≥ N, L-e ≤ a n ∧ a n ≤ L+e

private theorem arch (x : Rat) : ∃ n : Nat, x ≤ n := by
  refine ⟨x.ceil.toNat, ?_⟩
  rw [← Rat.intCast_natCast]
  exact Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _))

private theorem tends_const (x : Rat) : Tends (fun _ => x) x :=
  fun _ _ => ⟨0, fun _ _ => by grind⟩

private theorem tends_add {a b : Nat → Rat} {L M : Rat}
    (ha : Tends a L) (hb : Tends b M) :
    Tends (fun i => a i + b i) (L + M) := by
  intro e he
  obtain ⟨N, hN⟩ := ha (e/2) (by grind)
  obtain ⟨K, hK⟩ := hb (e/2) (by grind)
  refine ⟨N+K, ?_⟩
  intro i hi
  have := hN i (by omega)
  have := hK i (by omega)
  grind

private theorem tends_succ {a : Nat → Rat} {L : Rat} (h : Tends a L) :
    Tends (fun i => a (i+1)) L := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun n hn => hN _ (by omega)⟩

private theorem tends_half {a : Nat → Rat} {L x : Rat}
    (h : Tends a L) (hx : x = 1/2 ∨ x = -(1/2)) :
    Tends (fun i => x * a i) (x * L) := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, ?_⟩
  intro i hi
  have := hN i hi
  rcases hx with hx | hx <;> subst x <;> grind

/-- The elementary stable recurrence used twice in each Pascal column. -/
private theorem contraction {a b : Nat → Rat} {x L M : Rat}
    (hx : x = 1/2 ∨ x = -(1/2)) (step : ∀ n, a (n+1) = x * a n + b n)
    (eqn : L = x * L + M) (hb : Tends b M) : Tends a L := by
  intro e he
  obtain ⟨N, hN⟩ := hb (e/4) (by grind)
  let B := if a N ≤ L then L - a N else a N - L
  have base : -B ≤ a N - L ∧ a N - L ≤ B := by unfold B; split <;> grind
  have bound : ∀ i : Nat, let t := B - (i:Rat) * (e/4)
    let y := a (N+i) - L
    (-e ≤ y ∧ y ≤ e) ∨ (-t ≤ y ∧ y ≤ t) := by
      intro i
      dsimp only
      induction i with
      | zero => right; simp; grind
      | succ i ih =>
        have h := hN (N+i) (by omega)
        rw [← Nat.add_assoc, step, Rat.natCast_add]
        rcases hx with hx | hx <;> subst x <;> grind
  obtain ⟨K, hK⟩ := arch (B/(e/4))
  have hk : B ≤ (K:Rat)*(e/4) := by
    have h := Rat.mul_le_mul_of_nonneg_right hK (by grind : 0 ≤ e/4)
    rwa [Rat.div_mul_cancel (by grind)] at h
  refine ⟨N+K, ?_⟩
  intro n hn
  have hl : K ≤ n-N := by omega
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hl) (by grind : 0 ≤ e/4)
  have v := bound (n-N)
  dsimp only at v
  rw [show N+(n-N)=n by omega] at v
  grind

/-- Binomial coefficients in Pascal order. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n (j+1) + choose n j

def series (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m+1 => series f m + f m

def geom (x : Rat) (j : Nat) := series fun l => x^l * (choose l j : Rat)
def deriv (x : Rat) (j : Nat) := series fun l => l * x^l * (choose l j : Rat)

private theorem geom_zero (x : Rat) (m : Nat) :
    geom x 0 (m+1) = x * geom x 0 m + 1 := by
  unfold geom
  induction m with
  | zero => simp [series, choose]
  | succ m ih =>
    conv => lhs; rw [series, ih]
    rw [series, Rat.pow_succ, choose, choose]
    grind

private theorem geom_step (x : Rat) (j m : Nat) :
    geom x (j+1) (m+1) = x * geom x (j+1) m + x * geom x j m := by
  unfold geom
  induction m with
  | zero => simp [series, choose]
  | succ m ih =>
    conv => lhs; rw [series, ih]
    rw [series, series, Rat.pow_succ, choose, Rat.natCast_add]
    grind

private theorem deriv_zero (x : Rat) (m : Nat) :
    deriv x 0 (m+1) = x * deriv x 0 m + x * geom x 0 m := by
  unfold deriv geom
  induction m with
  | zero => simp [series]
  | succ m ih =>
    conv => lhs; rw [series, ih]
    rw [series, series, Rat.pow_succ, Rat.natCast_add, choose, choose]
    grind

private theorem deriv_step (x : Rat) (j m : Nat) :
    deriv x (j+1) (m+1) =
      x * deriv x (j+1) m + (x * deriv x j m + geom x (j+1) (m+1)) := by
  unfold deriv geom
  induction m with
  | zero => simp [series, choose]; grind
  | succ m ih =>
    conv => lhs; rw [series, ih]
    conv => rhs; rw [series, series, series]
    rw [Rat.pow_succ, Rat.natCast_add, choose, Rat.natCast_add]
    grind

/-- Limit of the weighted binomial transform from the two recurrences. -/
private theorem pascal_limit (x : Rat) (hx : x = 1/2 ∨ x = -(1/2))
    (G D : Nat → Rat)
    (g₀ : G 0 = x * G 0 + 1) (d₀ : D 0 = x * D 0 + x * G 0)
    (g : ∀ j, G (j+1) = x * G (j+1) + x * G j)
    (d : ∀ j, D (j+1) = x * D (j+1) + (x * D j + G (j+1))) (j : Nat) :
    Tends (geom x j) (G j) ∧ Tends (deriv x j) (D j) := by
  induction j with
  | zero =>
    have h := contraction hx (geom_zero x) g₀ (tends_const 1)
    exact ⟨h, contraction hx (deriv_zero x) d₀ (tends_half h hx)⟩
  | succ j ih =>
    have h := contraction hx (geom_step x j) (g j) (tends_half ih.1 hx)
    exact ⟨h, contraction hx (deriv_step x j) (d j)
      (tends_add (tends_half ih.2 hx) (tends_succ h))⟩

theorem positive_limit (j : Nat) :
    Tends (deriv (1/2) j) (4*j+2) := by
  refine (pascal_limit (1/2) (Or.inl rfl) (fun _ => 2)
    (fun i => 4*i+2) ?_ ?_ ?_ ?_ j).2
  · decide +kernel
  · decide +kernel
  · intro; grind
  · intro; rw [Rat.natCast_add]; grind

theorem negative_limit (j : Nat) :
    Tends (deriv (-(1/2)) j) (((4:Rat)*j-2)/9 * (-(1/3))^j) := by
  refine (pascal_limit (-(1/2)) (Or.inr rfl) (fun i => 2/3 * (-(1/3))^i)
    (fun i => ((4:Rat)*i-2)/9 * (-(1/3))^i) ?_ ?_ ?_ ?_ j).2
  · decide +kernel
  · decide +kernel
  · intro; rw [Rat.pow_succ]; grind
  · intro; rw [Rat.natCast_add, Rat.pow_succ]; grind

private theorem correction_eq (j : Nat) :
    correction j = ((2:Rat)*j-1)/9 * (-(1/3))^j := by
  have h : (-(1/3):Rat)^j * 3^j = (-1:Rat)^j := by
    induction j with
    | zero => decide +kernel
    | succ j ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]; grind
  have nz : (3:Rat)^(j+2) ≠ 0 := by
    have := Rat.pow_pos (n:=j+2) (by decide : (0:Rat) < 3)
    grind
  unfold correction
  have eq := Rat.div_mul_cancel (a:=(-1:Rat)^j*(2*j-1)) nz
  rw [← h, Rat.pow_succ, Rat.pow_succ] at eq ⊢
  grind

def beta (l : Nat) : Rat :=
  if l % 2 = 0 then (l:Rat)*(1/2)^l else 0

def partialWeight (j : Nat) := series fun l => beta l * (choose l j : Rat)

private theorem signs (l : Nat) :
    (l % 2 = 0 ∧ (-(1/2):Rat)^l = (1/2:Rat)^l) ∨
    (l % 2 = 1 ∧ (-(1/2):Rat)^l = -((1/2:Rat)^l)) := by
  induction l with
  | zero => decide +kernel
  | succ l ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    rcases ih with ⟨h, e⟩ | ⟨h, e⟩
    · right; constructor
      · omega
      · rw [e]; grind
    · left; constructor
      · omega
      · rw [e]; grind

theorem filter_even (j m : Nat) :
    partialWeight j m = (1/2) * (deriv (1/2) j m + deriv (-(1/2)) j m) := by
  unfold partialWeight deriv
  induction m with
  | zero => simp [series]; grind
  | succ m ih =>
    rw [series, series, series, ih]
    unfold beta
    rcases signs m with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e, h] <;> split <;> grind

/-- The limit in equation (8), with the parity filter included. -/
theorem weight_formula (j : Nat) : Tends (partialWeight j) (w j) := by
  have h := tends_half (tends_add (positive_limit j) (negative_limit j)) (Or.inl rfl)
  have eq : w j =
      1/2 * (4*(j:Rat)+2+((4:Rat)*j-2)/9 * (-(1/3))^j) := by
    unfold w
    rw [correction_eq]
    grind
  rw [eq, show partialWeight j = _ from funext (filter_even j)]
  exact h

/-- The alternating sum in (5), from the first term downwards. -/
def alt (a : Nat → Rat) : Nat → (Nat → Nat) → Rat
  | 0, F => a 0 * (F 0 : Rat)
  | r+1, F => a (r+1) * (F 0 : Rat) - alt a r (fun i => F (i+1))

theorem alt_bounds (a : Nat → Rat) (r : Nat)
    (ha : ∀ j ≤ r, 0 ≤ a j) (hm : ∀ j < r, a j ≤ a (j+1))
    (F : Nat → Nat) (hf : ∀ i < r, F (i+1) ≤ F i) :
    0 ≤ alt a r F ∧ alt a r F ≤ a r * (F 0 : Rat) := by
  induction r generalizing F with
  | zero =>
    rw [alt]
    exact ⟨Rat.mul_nonneg (ha 0 (by omega)) Rat.natCast_nonneg, Rat.le_refl⟩
  | succ r ih =>
    have step := ih (fun j h => ha j (by omega)) (fun j h => hm j (by omega))
      (fun i => F (i+1)) (fun i h => hf (i+1) (by omega))
    have p := Rat.mul_le_mul_of_nonneg_right (hm r (by omega))
      (Rat.natCast_nonneg (a:=F 1))
    have q := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (hf 0 (by omega))) (ha (r+1) (by omega))
    rw [alt]
    grind

/-- No cutoff on the diagram size. -/
theorem contribution_nonnegative (r : Nat) (F : Nat → Nat)
    (hf : ∀ i < r, F (i+1) ≤ F i) : 0 ≤ alt w r F := by
  exact (alt_bounds w r (fun j _ => Rat.le_of_lt (w_pos j))
    (fun j _ => by have := w_gap j; grind) F hf).1

theorem empty_contribution : alt w 0 (fun _ => 1) = 8/9 := by decide +kernel

/-- The quantitative proof also uses a truncation of this test. -/
theorem truncated_nonnegative (r m : Nat) (F : Nat → Nat)
    (hf : ∀ i < r, F (i+1) ≤ F i)
    (tail : ∀ j ≤ r, w j - 1/2 ≤ partialWeight j m ∧ partialWeight j m ≤ w j) :
    0 ≤ alt (fun j => partialWeight j m) r F := by
  apply (alt_bounds _ r _ _ F hf).1
  · intro j hj
    have := (tail j hj).1
    have := (correction_bound j).1
    unfold w at *
    grind
  · intro j hj
    have := (tail j (by omega)).2
    have := (tail (j+1) (by omega)).1
    have := w_gap j
    grind

private theorem tends_sub {a b : Nat → Rat} {L M : Rat}
    (ha : Tends a L) (hb : Tends b M) :
    Tends (fun i => a i - b i) (L - M) := by
  intro e he
  obtain ⟨N, hN⟩ := ha (e/2) (by grind)
  obtain ⟨K, hK⟩ := hb (e/2) (by grind)
  refine ⟨N+K, ?_⟩
  intro i hi
  have := hN i (by omega)
  have := hK i (by omega)
  grind

private theorem tends_mul_nat {a : Nat → Rat} {L : Rat} (c : Nat)
    (ha : Tends a L) : Tends (fun i => a i * (c:Rat)) (L * (c:Rat)) := by
  induction c with
  | zero => simpa using tends_const 0
  | succ c ih =>
    have h := tends_add ih ha
    have mul : ∀ z : Rat, z * (↑(c+1:Nat):Rat) = z * (c:Rat) + z := by
      intro z
      rw [Rat.natCast_add]
      grind
    simp only [mul]
    exact h

def U (r : Nat) (F : Nat → Nat) (l : Nat) : Rat :=
  alt (fun j => (choose l j : Rat)) r F

def weighted (r : Nat) (F : Nat → Nat) := series fun l => beta l * U r F l

private theorem split_zero (m : Nat) (F : Nat → Nat) :
    weighted 0 F m = partialWeight 0 m * (F 0 : Rat) := by
  unfold weighted U partialWeight
  induction m with
  | zero => simp [series]
  | succ m ih => rw [series, series, ih, alt]; grind

private theorem split_succ (m r : Nat) (F : Nat → Nat) :
    weighted (r+1) F m =
      partialWeight (r+1) m * (F 0 : Rat) - weighted r (fun i => F (i+1)) m := by
  unfold weighted U partialWeight
  induction m with
  | zero => simp [series]; grind
  | succ m ih => rw [series, series, series, ih, alt]; grind

/-- Equation (5) followed by the even weighted sum.
This statement includes convergence for each fixed tail. -/
theorem weighted_limit (r : Nat) (F : Nat → Nat) :
    Tends (weighted r F) (alt w r F) := by
  induction r generalizing F with
  | zero =>
    rw [show weighted 0 F = _ from funext (fun m => split_zero m F), alt]
    exact tends_mul_nat (F 0) (weight_formula 0)
  | succ r ih =>
    rw [show weighted (r+1) F = _ from funext (fun m => split_succ m r F), alt]
    exact tends_sub (tends_mul_nat (F 0) (weight_formula (r+1))) (ih _)

/-- Strict positivity of the limit for every nonempty family of tableaux. -/
theorem positive_tail (r : Nat) (F : Nat → Nat)
    (hf : ∀ i < r, F (i+1) ≤ F i) (h₀ : 0 < F 0) :
    Tends (weighted r F) (alt w r F) ∧ 0 < alt w r F := by
  have h : (0:Rat) < (F 0 : Rat) := by
    have h' := Rat.natCast_le_natCast.mpr (show 1 ≤ F 0 by omega)
    grind
  refine ⟨weighted_limit r F, ?_⟩
  cases r with
  | zero => rw [alt]; exact Rat.mul_pos (w_pos 0) h
  | succ r =>
    have b := (alt_bounds w r (fun j _ => Rat.le_of_lt (w_pos j))
      (fun j _ => by have := w_gap j; grind) (fun i => F (i+1))
      (fun i hi => hf (i+1) (by omega))).2
    have p := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (hf 0 (by omega))) (Rat.le_of_lt (w_pos r))
    have q := Rat.mul_lt_mul_of_pos_right (w_gap r) h
    rw [alt]
    grind

/-- Convergence to the full coefficient gives a one-sided bound as well. -/
theorem weight_bounds (j m : Nat) :
    0 ≤ partialWeight j m ∧ partialWeight j m ≤ w j := by
  have step : ∀ n, partialWeight j n ≤ partialWeight j (n+1) := by
    intro n
    have hn : 0 ≤ beta n := by
      unfold beta
      split
      · exact Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.le_of_lt (Rat.pow_pos (by decide +kernel)))
      · exact Rat.le_refl
    have hp := Rat.mul_nonneg hn (Rat.natCast_nonneg (a:=choose n j))
    unfold partialWeight
    rw [series]
    grind
  have mono : ∀ a b : Nat, a ≤ b → partialWeight j a ≤ partialWeight j b := by
    intro a b h
    induction h with
    | refl => exact Rat.le_refl
    | step _ ih => exact Rat.le_trans ih (step _)
  refine ⟨mono 0 m (Nat.zero_le m), ?_⟩
  apply Classical.byContradiction
  intro h
  have he : 0 < (partialWeight j m - w j)/2 := by grind
  obtain ⟨N, hN⟩ := weight_formula j _ he
  have := (hN (N + m) (by omega)).2
  have := mono m (N+m) (by omega)
  grind

private theorem weight_upper (j m : Nat) : partialWeight j m ≤ 2*j+2 := by
  have h := (weight_bounds j m).2
  have := (correction_bound j).2
  unfold w at h
  grind

/-- The eventual cutoff depends on K alone, even when the input list varies. -/
private theorem near_weights (K : Nat) :
    ∃ N, ∀ m ≥ N, ∀ j ≤ K, w j - 1/4 ≤ partialWeight j m := by
  induction K with
  | zero =>
    obtain ⟨N, h⟩ := weight_formula 0 (1/4) (by decide +kernel)
    refine ⟨N, ?_⟩
    intro m hm j hj
    rw [show j=0 by omega]
    exact (h m hm).1
  | succ K ih =>
    obtain ⟨N, h⟩ := ih
    obtain ⟨N', h'⟩ := weight_formula (K+1) (1/4) (by decide +kernel)
    refine ⟨N+N', ?_⟩
    intro m hm j hj
    by_cases t : j ≤ K
    · exact h _ (by omega) _ t
    · rw [show j=K+1 by omega]
      exact (h' m (by omega)).1

def envelope (r : Nat) (F : Nat → Nat) : Rat :=
  ((r:Rat)+1) * ((r:Rat)+2) * (F 0 : Rat)

theorem weighted_bounds (r m : Nat) (F : Nat → Nat)
    (hf : ∀ i < r, F (i+1) ≤ F i) :
    -envelope r F ≤ weighted r F m ∧ weighted r F m ≤ envelope r F := by
  induction r generalizing F with
  | zero =>
    rw [split_zero]
    have h := Rat.mul_le_mul_of_nonneg_right (weight_upper 0 m)
      (Rat.natCast_nonneg (a:=F 0))
    have h' := Rat.mul_nonneg (weight_bounds 0 m).1 (Rat.natCast_nonneg (a:=F 0))
    unfold envelope
    grind
  | succ r ih =>
    have h := Rat.mul_le_mul_of_nonneg_right (weight_upper (r+1) m)
      (Rat.natCast_nonneg (a:=F 0))
    have h' := Rat.mul_nonneg (weight_bounds (r+1) m).1 (Rat.natCast_nonneg (a:=F 0))
    have h₁ := Rat.natCast_nonneg (a:=r)
    have h₂ : 0 ≤ ((r:Rat)+1) * ((r:Rat)+2) := Rat.mul_nonneg (by grind) (by grind)
    have h₃ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
      (hf 0 (by omega))) h₂
    have v := ih (fun i => F (i+1)) (fun i hi => hf (i+1) (by omega))
    rw [split_succ]
    unfold envelope at *
    rw [Rat.natCast_add] at h ⊢
    grind

private theorem weighted_alt (r m : Nat) (F : Nat → Nat) :
    weighted r F m = alt (fun j => partialWeight j m) r F := by
  induction r generalizing F with
  | zero => rw [split_zero, alt]
  | succ r ih => rw [split_succ, alt, ih]

/-- One tail shape. Coefficients include the mass of any folded transpose.
The order condition is the only property of tableau counts used below. -/
structure Term where
  r : Nat
  F : Nat → Nat
  decreasing : ∀ i < r, F (i+1) ≤ F i
  mass : Rat
  nonnegative : 0 ≤ mass

/-- The distinguished contribution 1 comes from the trivial character. -/
def equation : List Term → Nat → Rat
  | [], _ => 1
  | t::ts, l => t.mass * U t.r t.F l + equation ts l

def budget (K : Nat) : List Term → Rat
  | [] => 0
  | t::ts => (if t.r ≤ K then 0 else t.mass * envelope t.r t.F) + budget K ts

def test (ts : List Term) := series fun l => beta l * equation ts l

private theorem test_nil (m : Nat) : test [] m = partialWeight 0 m := by
  unfold test partialWeight
  induction m with
  | zero => rfl
  | succ m ih => rw [series, series, ih, equation, choose]; grind

private theorem test_cons (m : Nat) (t : Term) (ts : List Term) :
    test (t::ts) m = t.mass * weighted t.r t.F m + test ts m := by
  unfold test weighted
  induction m with
  | zero => simp [series]; grind
  | succ m ih => rw [series, series, series, ih, equation]; grind

private theorem test_lower (m K : Nat) (ts : List Term)
    (near : ∀ j ≤ K, w j - 1/4 ≤ partialWeight j m) :
    partialWeight 0 m - budget K ts ≤ test ts m := by
  induction ts with
  | nil => rw [test_nil, budget]; grind
  | cons t ts ih =>
    rw [test_cons, budget]
    split
    · rename_i ht
      have h : 0 ≤ weighted t.r t.F m := by
        rw [weighted_alt]
        apply truncated_nonnegative _ _ _ t.decreasing
        intro j hj
        have p := near j (by omega)
        exact ⟨by grind, (weight_bounds j m).2⟩
      have := Rat.mul_nonneg t.nonnegative h
      grind
    · have := Rat.mul_le_mul_of_nonneg_left
        (weighted_bounds t.r m t.F t.decreasing).1 t.nonnegative
      grind

private theorem test_small (ts : List Term) (m : Nat)
    (bad : ∀ l < m, l % 2 = 0 → equation ts l ≤ 1/4) :
    test ts m ≤ partialWeight 0 m * (1/4) := by
  induction m with
  | zero => unfold test partialWeight; simp [series]
  | succ m ih =>
    have recBound := ih (fun l hl => bad l (by omega))
    unfold test partialWeight at *
    rw [series, series, choose]
    by_cases h : m % 2 = 0
    · have hb : 0 ≤ beta m := by
        unfold beta
        rw [ite_eq_left h]
        exact Rat.mul_nonneg Rat.natCast_nonneg
          (Rat.le_of_lt (Rat.pow_pos (by decide +kernel)))
      have := Rat.mul_le_mul_of_nonneg_left (bad m (by omega) h) hb
      grind
    · rw [show beta m = 0 by simp [beta, h]]
      grind

/-- A uniform finite obstruction. First fix K and then a cutoff N.
For every finite list, even if it depends on N, the equations cannot
all be small when the tail beyond K has total budget at most 1/4. -/
theorem finite_obstruction (K : Nat) :
    ∃ N : Nat, ∀ m ≥ N, ∀ ts : List Term, budget K ts ≤ 1/4 →
      ∃ l < m, l % 2 = 0 ∧ 1/4 < equation ts l := by
  obtain ⟨N, hN⟩ := near_weights K
  refine ⟨N, ?_⟩
  intro m hm ts hmass
  have lower := test_lower m K ts (hN m hm)
  have main := hN m hm 0 (Nat.zero_le K)
  rw [w_zero] at main
  apply Classical.byContradiction
  intro none
  have bad : ∀ l < m, l % 2 = 0 → equation ts l ≤ 1/4 := by
    intro l hl he
    apply Classical.byContradiction
    exact fun h => none ⟨l,hl,he,Rat.not_le.mp h⟩
  have := test_small ts m bad
  grind

#print axioms weight_formula
#print axioms weighted_limit
#print axioms contribution_nonnegative
#print axioms truncated_nonnegative
#print axioms positive_tail
#print axioms weighted_bounds
#print axioms finite_obstruction

end EvenCycle
