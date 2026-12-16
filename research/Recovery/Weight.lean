import Separator.Exposure

/-! Incidence scores for binary edge colors. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type}

structure Color (V : Type) where
  w : V → V → Nat
  sym : ∀ u v, w u v = w v u
  unit : ∀ u v, w u v ≤ 1
  zero : ∀ u, w u u = 0

def atVertex (c : Color V) (p : V → V) (i : V) := c.w i (p i)
def score (G : Graph V) (c : Color V) (p : V → V) : Nat :=
  total G.vs (atVertex c p)

def opposite (c : Color V) : Color V where
  w u v := if u = v then 0 else 1-c.w u v
  sym := by intro u v; rw [c.sym u v]; grind
  unit := by intro u v; split <;> omega
  zero := by simp

theorem oppositeScore (G : Graph V) (c : Color V) {p : V → V} (pf : Full p) :
    score G (opposite c) p + score G c p = G.vs.length := by
  unfold score
  rw [←addTotal]
  have h : G.vs.length = total G.vs (fun _ => 1) := by simp
  rw [h]
  apply changeTotal
  intro i _
  simp [opposite,atVertex,Ne.symm (pf i)]
  have := c.unit i (p i)
  omega

variable [DecidableEq V]

def penalty (b : V → V) (hb : Inv b) : Color V where
  w u v := if u = v ∨ v = b u then 0 else 1
  sym := by
    intro u v
    have := hb u
    have := hb v
    grind
  unit := by intro u v; split <;> omega
  zero := by simp

theorem penaltyScore (G : Graph V) (b : V → V) (hb : Inv b) (p : V → V) :
    score G (penalty b hb) p = cost G b p := by
  apply changeTotal
  intro i _
  simp [atVertex,penalty,charge,eq_comm]

theorem subadditive (G : Graph V) (b p q : V → V) :
    cost G b q ≤ cost G b p + cost G p q := by
  change total G.vs (charge b q) ≤ total G.vs (charge b p) + total G.vs (charge p q)
  rw [←addTotal]
  apply lessTotal
  intro i _
  unfold charge
  grind

theorem repairBound (G : Graph V) (c : Color V) (p q : V → V) :
    score G c q ≤ score G c p + cost G p q := by
  change _ ≤ _ + total G.vs (charge p q)
  unfold score
  rw [←addTotal]
  apply lessTotal
  intro i _
  have := c.unit i (q i)
  have := c.zero i
  unfold charge atVertex
  grind

theorem updateWeight {G : Graph V} {p q : V → V} {x y : V} (c : Color V)
    (xy : x ≠ y) (h : ∀ i, i ≠ x → i ≠ y → q i = p i) :
    score G c q + atVertex c p x + atVertex c p y =
    score G c p + atVertex c q x + atVertex c q y := by
  have mem : y ∈ G.vs.erase x := (List.mem_erase_of_ne (Ne.symm xy)).mpr (G.full y)
  have n : (G.vs.erase x).Nodup := G.unique.erase x
  have erase (l : List V) (f : V → Nat) (i : V) (hi : i ∈ l) :
      total l f = f i + total (l.erase i) f := by
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      by_cases e : a=i
      · subst a; simp
      · have m : i ∈ l := by simpa [Ne.symm e] using hi
        have := ih m
        rw [consTotal, List.erase_cons_tail (by simp [e] : ¬(a == i) = true),consTotal]
        omega
  have same : total ((G.vs.erase x).erase y) (atVertex c q) =
      total ((G.vs.erase x).erase y) (atVertex c p) := by
    apply changeTotal
    intro i hi
    have eq := h i (fun e => G.unique.not_mem_erase (e ▸ List.erase_subset hi))
      (fun e => n.not_mem_erase (e ▸ hi))
    unfold atVertex; rw [eq]
  unfold score
  rw [erase _ (atVertex c q) _ (G.full x),erase _ _ y mem,same,
      erase _ (atVertex c p) _ (G.full x),erase _ _ y mem]
  omega

theorem deleteScore (G : Graph V) (c : Color V) {p : V → V}
    (inv : Inv p) {x : V} (nx : p x ≠ x) :
    score G c (cut p x) + 2*atVertex c p x = score G c p := by
  have z := updateWeight (G:=G) (p:=p) (q:=cut p x) c (Ne.symm nx)
    (by intro i a b; simp [cut,a,b])
  have same : atVertex c p (p x) = atVertex c p x := by
    unfold atVertex; rw [inv x,c.sym]
  have one : atVertex c (cut p x) x = 0 := by simp [atVertex,cut,c.zero]
  have two : atVertex c (cut p x) (p x) = 0 := by simp [atVertex,cut,c.zero]
  omega

theorem addScore (G : Graph V) (c : Color V) {p : V → V}
    {x y : V} (xy : x ≠ y) (px : p x = x) (py : p y = y) :
    score G c (join p x y) = score G c p + 2*c.w x y := by
  have z := updateWeight (G:=G) (p:=p) (q:=join p x y) c xy
    (by intro i a b; simp [join,a,b])
  simp [atVertex,px,py,c.zero,join,Ne.symm xy] at z
  rw [c.sym y x] at z
  omega

theorem deleteCost (G : Graph V) {b p : V → V} (hb : Inv b)
    (inv : Inv p) {x : V} (nx : p x ≠ x) : cost G b (cut p x) ≤ cost G b p := by
  have h := deleteScore G (penalty b hb) inv nx
  rw [penaltyScore,penaltyScore] at h
  omega

theorem addCost (G : Graph V) {b p : V → V} (hb : Inv b)
    {x y : V} (xy : x ≠ y) (px : p x=x) (py : p y=y) :
    cost G b (join p x y) ≤ cost G b p + 2 := by
  have h := addScore G (penalty b hb) xy px py
  rw [penaltyScore,penaltyScore] at h
  have := (penalty b hb).unit x y
  omega

end
end Recovery
