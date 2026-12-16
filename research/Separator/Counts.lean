import CliqueCompletion

/-! Finite sums used in the separator proof. Only Lean core is required. -/

namespace Separator
open CliqueCompletion
noncomputable section
open Classical

variable {V W : Type}

def total (l : List V) (f : V → Nat) := (l.map f).sum
def one (P : Prop) : Nat := if P then 1 else 0
def mass (l : List V) (C : V → Prop) := total l (fun i => one (C i))
def size (G : Graph V) (C : V → Prop) := mass G.vs C

@[simp] theorem yes {P : Prop} (h : P) : one P = 1 := by simp [one,h]
@[simp] theorem no {P : Prop} (h : ¬P) : one P = 0 := by simp [one,h]
theorem bit (P : Prop) : one P ≤ 1 := by unfold one; split <;> omega

@[simp] theorem nilTotal (f : V → Nat) : total [] f = 0 := rfl
@[simp] theorem consTotal (x : V) (l : List V) (f : V → Nat) :
    total (x::l) f = f x + total l f := by simp [total]
@[simp] theorem constTotal (l : List V) (a : Nat) :
    total l (fun _ => a) = l.length*a := by
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem changeTotal {l : List V} {f g : V → Nat}
    (h : ∀ u, u ∈ l → f u = g u) : total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]

theorem lessTotal {l : List V} {f g : V → Nat}
    (h : ∀ u, u ∈ l → f u ≤ g u) : total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [consTotal, consTotal]
    exact Nat.add_le_add (h v (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem addTotal (l : List V) (f g : V → Nat) :
    total l (fun i => f i+g i) = total l f + total l g := by
  induction l <;> simp_all <;> omega

theorem mulTotal (l : List V) (a : Nat) (f : V → Nat) :
    total l (fun i => a*f i) = a * total l f := by
  induction l <;> simp_all [Nat.mul_add]

theorem totalMul (l : List V) (f : V → Nat) (a : Nat) :
    total l (fun i => f i*a) = total l f * a := by
  induction l <;> simp_all [Nat.add_mul]

theorem swapTotal (l : List V) (a : List W) (f : V → W → Nat) :
    total l (fun i => total a (f i)) = total a (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [consTotal, ih, addTotal]

theorem totalTerm {l : List V} (f : V → Nat) {i : V} (h : i ∈ l) :
    f i ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [consTotal]
    rcases List.mem_cons.mp h with h|h
    · subst i; omega
    · exact Nat.le_trans (ih h) (by omega)

theorem totalOne {l : List V} (h : l.Nodup) (i : V) (f : V → Nat) :
    total l (fun j => one (j = i)*f j) = one (i ∈ l)*f i := by
  induction l with
  | nil => simp [one]
  | cons x l ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp h
    rw [consTotal, ih nd]
    by_cases e : x = i
    · subst i; simp [nx]
    · simp [e,Ne.symm e]

theorem invTotal (G : Graph V) {p : V → V} (hp : Inv p) (f : V → Nat) :
    total G.vs (fun u => f (p u)) = total G.vs f := by
  have h (u : V) : total G.vs (fun v => one (v = p u)*f v) = f (p u) := by
    rw [totalOne G.unique, yes (G.full _), Nat.one_mul]
  conv => lhs; arg 2; ext u; rw [←h u]
  rw [swapTotal G.vs G.vs (fun u v => one (v = p u)*f v)]
  apply changeTotal
  intro j _
  have he (i : V) : (j = p i) = (i = p j) := by
    apply propext
    unfold CliqueCompletion.Inv at hp
    grind
  simp only [he]
  rw [totalOne G.unique (p j) (fun _ => f j),yes (G.full _), Nat.one_mul]

theorem invSize (G : Graph V) {p : V → V} (hp : Inv p) (A : V → Prop) :
    size G (fun u => A (p u)) = size G A := invTotal G hp (fun i => one (A i))

theorem sameSize {G : Graph V} {A B : V → Prop} (h : ∀ i, A i ↔ B i) :
    size G A = size G B := by rw [show A = B from funext (fun i => propext (h i))]

theorem subSize {G : Graph V} {A B : V → Prop} (h : ∀ i, A i → B i) :
    size G A ≤ size G B := by
  apply lessTotal
  intro i _
  by_cases ha : A i
  · simp [ha,h i ha]
  · rw [no ha]; omega

theorem imageSize {G : Graph V} {A B : V → Prop} {p : V → V}
    (hp : Inv p) (h : ∀ i, A i → B (p i)) : size G A ≤ size G B := by
  exact Nat.le_trans (subSize (B := fun i => B (p i)) h) (Nat.le_of_eq (invSize G hp B))

theorem boundSize (G : Graph V) (A : V → Prop) : size G A ≤ G.vs.length := by
  have h : size G A ≤ total G.vs (fun _ => 1) := lessTotal (fun i _ => bit (A i))
  simpa using h

theorem posSize (G : Graph V) {A : V → Prop} {i : V} (hi : A i) : 0 < size G A := by
  have h := totalTerm (fun j => one (A j)) (G.full i)
  rw [yes hi] at h
  exact h

theorem singleton (G : Graph V) (i : V) : size G (fun j => j = i) = 1 := by
  simpa [size,mass,G.full] using totalOne G.unique i (fun _ => 1)

theorem addSize {G : Graph V} {A B C : V → Prop}
    (h : ∀ i, C i ↔ A i ∨ B i) (dis : ∀ i, A i → ¬B i) :
    size G C = size G A + size G B := by
  unfold size mass
  rw [←addTotal]
  apply changeTotal
  intro i _
  rw [h i]
  by_cases a : A i
  · simp [a,dis i a]
  · simp [a]

theorem splitSize (G : Graph V) (A B : V → Prop) :
    size G A = size G (fun i => A i ∧ B i) + size G (fun i => A i ∧ ¬B i) :=
  addSize (by grind) (by grind)

theorem complSize (G : Graph V) (A : V → Prop) :
    size G A + size G (fun i => ¬A i) = G.vs.length := by
  rw [← addSize (C := fun _ => True) (by grind) (by grind)]
  simp [size,mass]

theorem unionBound {G : Graph V} {A B C : V → Prop}
    (h : ∀ i, C i → A i ∨ B i) : size G C ≤ size G A + size G B := by
  unfold size mass
  rw [←addTotal]
  apply lessTotal
  intro i _
  by_cases hc : C i
  · rw [yes hc]
    rcases h i hc with ha|hb
    · rw [yes ha]; omega
    · rw [yes hb]; omega
  · rw [no hc]; omega

end
end Separator
