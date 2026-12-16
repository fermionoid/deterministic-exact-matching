import Init

/-!
Incidence identities for the first nonzero homogeneous part of a shifted
matching polynomial. We work in normalized coordinates: in each matching
use the factor a(e)*(1+X(e)). All centre signs are included in its weight.
No graph search or finite-field computation is assumed here.
-/
namespace Response

variable {E A : Type} [DecidableEq E]

def includes (s m : List E) : Bool := s.all fun e => m.contains e

def total {B : Type} (xs : List B) (f : B → Int) := (xs.map f).sum

def entry (edges : A → List E) (w : A → Int) (s : List E) (m : A) :=
  if includes s (edges m) then w m else 0

/-- For distinct edges in s, the coefficient of their square-free monomial.
Repeated requirements are harmless for the counting identity. -/
def coeff (F : List A) (edges : A → List E) (w : A → Int) (s : List E) :=
  total F (entry edges w s)

theorem addTotal {B : Type} (l : List B) (f g : B → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem swapTotal {B C : Type} (l : List B) (r : List C) (f : B → C → Int) :
    total l (fun x => total r (f x)) =
    total r (fun y => total l (fun x => f x y)) := by
  induction r with
  | nil =>
    induction l with
    | nil => simp [total]
    | cons x t h => simp [total] at h ⊢; exact h
  | cons y t ih =>
    have s : ∀ x, total (y::t) (f x) = f x y + total t (f x) := by
      intro x
      simp [total]
    have eq : (fun x => total (y::t) (f x)) = (fun x => f x y + total t (f x)) :=
      funext s
    rw [eq]
    rw [addTotal, ih]
    simp [total]

theorem hits (star : List E) (m : A) (edges : A → List E)
    (w : A → Int) (s : List E) :
    total star (fun e => entry edges w (e::s) m) =
      ((star.filter (edges m).contains).length : Int) * entry edges w s m := by
  induction star with
  | nil => simp [total]
  | cons e t ih =>
    have eq : entry edges w (e::s) m =
        if (edges m).contains e then entry edges w s m else 0 := by
      by_cases yes : e ∈ edges m <;> simp [entry,includes,yes] <;> grind
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [eq, ih, List.filter_cons]
    split <;> simp <;> grind

/-- Specialize to an incident star (k=1) or to all red edges (k=r).
The statement allows any list of physical matchings with signed weights. -/
theorem balance (F : List A) (edges : A → List E) (w : A → Int)
    (star s : List E) (k : Nat)
    (cover : ∀ m ∈ F, (star.filter (edges m).contains).length = k) :
    total star (fun e => coeff F edges w (e::s)) = (k : Int) * coeff F edges w s := by
  unfold coeff
  rw [swapTotal star F (fun e m => entry edges w (e::s) m)]
  induction F with
  | nil => simp [total]
  | cons m t ih =>
    have first := hits star m edges w s
    rw [cover m (by simp)] at first
    have rest := ih (fun a ha => cover a (List.mem_cons_of_mem _ ha))
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [first, rest, Int.mul_add]

omit [DecidableEq E] in
theorem totalZero (star : List E) (f : E → Int) (h : ∀ e ∈ star, f e = 0) :
    total star f = 0 := by
  induction star with
  | nil => simp [total]
  | cons e t ih =>
    have a := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [total,List.sum_cons,List.map_cons] at *
    rw [h e (by simp),a,Int.add_zero]

theorem firstBalance (F : List A) (edges : A → List E) (w : A → Int)
    (star s : List E) (k : Nat)
    (cover : ∀ m ∈ F, (star.filter (edges m).contains).length = k)
    (zero : coeff F edges w s = 0) :
    total star (fun e => coeff F edges w (e::s)) = 0 := by
  rw [balance _ _ _ _ _ _ cover,zero,Int.mul_zero]

/-- No nonzero linear slice of the first layer can have just one
nonzero entry on any of the vertex stars that it touches. -/
theorem otherChoice (F : List A) (edges : A → List E) (w : A → Int)
    (e : E) (star s : List E)
    (cover : ∀ m ∈ F, ((e::star).filter (edges m).contains).length = 1)
    (zero : coeff F edges w s = 0) (nz : coeff F edges w (e::s) ≠ 0) :
    ∃ x ∈ star, coeff F edges w (x::s) ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have left := firstBalance F edges w (e::star) s 1 cover zero
  have right := totalZero star (fun x => coeff F edges w (x::s)) (by
    intro x hx
    exact Classical.byContradiction (fun bad => h ⟨x,hx,bad⟩))
  simp only [total,List.map_cons,List.sum_cons] at left right
  exact nz (by omega)

end Response

#print axioms Response.addTotal
#print axioms Response.swapTotal
#print axioms Response.hits
#print axioms Response.balance
#print axioms Response.firstBalance
#print axioms Response.totalZero
#print axioms Response.otherChoice

namespace Response

/-- A signed integer digit expansion, lowest degree first. -/
def digits (B : Int) : List Int → Int
  | [] => 0
  | a :: t => a + B * digits B t

theorem smallDigit (a B b : Int) (lo : -B < a) (hi : a < B)
    (zero : a + B*b = 0) : a = 0 ∧ b = 0 := by
  by_cases h : b=0
  · simp [h] at zero
    exact ⟨zero,h⟩
  have hB : 0 ≤ B := by omega
  by_cases s : b>0
  · have step := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) hB
    rw [Int.mul_one] at step
    omega
  · have step := Int.mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) hB
    simp only [Int.mul_neg,Int.mul_one] at step
    omega

theorem digitTest (B : Int) (xs : List Int)
    (small : ∀ a ∈ xs, -B < a ∧ a < B) :
    digits B xs = 0 ↔ ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp [digits]
  | cons a xs ih =>
    have c := small a (by simp)
    have t := ih (fun y h => small y (List.mem_cons_of_mem a h))
    constructor
    · intro z
      obtain ⟨ha,hb⟩ := smallDigit a B _ c.1 c.2 (by simpa only [digits] using z)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact ha
      · exact t.mp hb y h
    · intro h
      have a0 := h a (by simp)
      have b0 := t.mpr (fun y hy => h y (List.mem_cons_of_mem a hy))
      rw [digits,a0,b0]
      simp

/-- Different response degrees cannot collide after adding a sufficiently
large offset to every marked edge exponent. -/
theorem separateDegrees (d f a b offset : Nat) (small : a < offset) (large : d < f) :
    d*offset+a < f*offset+b := by
  have h := Nat.mul_le_mul_right offset (show d+1 ≤ f by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

/-- Greedy strict improvement for two incorrectly ordered bipartite partners. -/
theorem monge (a b c d : Int) (ab : a < b) (cd : c < d) :
    a*d + b*c < a*c + b*d := by
  have p := Int.mul_pos (show 0 < b-a by omega) (show 0 < d-c by omega)
  have : (b-a)*(d-c) = a*c+b*d-(a*d+b*c) := by grind
  omega

theorem pairLargest (a b c d : Int) (ab : a < b) (bc : b < c) (cd : c < d) :
    a*c + b*d < a*b + c*d ∧ a*d + b*c < a*b + c*d := by
  have p := monge a d b c (by omega) bc
  have q := monge a b c d ab cd
  rw [Int.mul_comm d b,Int.mul_comm d c] at p
  omega

end Response

#print axioms Response.smallDigit
#print axioms Response.digitTest
#print axioms Response.separateDegrees
#print axioms Response.monge
#print axioms Response.pairLargest
