import Separator.Deficiency

/-! The layer before an optional clique addition. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

/-- A set of separator vertices X and a reached region D. The quantity u
counts a budget of vertices. The last condition is the matching deficiency
form of the estimate. -/
structure Layer (G : Graph V) (a u : Nat) (X D : V → Prop) : Prop where
  separate : ∀ i, D i → ¬ X i
  boundary : ∀ i j, D i → G.edge i j → D j ∨ X j
  order : u ≤ G.vs.length
  reach : u ≤ size G (fun i => D i ∨ X i)
  nontrivial : a ≤ 3*u
  cost : ∀ p, Legal G p → a * (size G X + 2) ≤ a * holes G p D + 6*u

theorem matchedBoundary {G : Graph V} {X D : V → Prop}
    (boundary : ∀ i j, D i → G.edge i j → D j ∨ X j)
    {p : V → V} (hp : Legal G p) (full : Full p) :
    holes G p D ≤ size G X := by
  apply imageSize hp.1
  intro i h
  have hi := h.1
  have no := full i
  have hx := boundary i (p i) hi ((hp.2 i).resolve_left no)
  have hh := h.2
  unfold part at hh
  grind

theorem maxCost (G : Graph V) [DecidableEq V] (b p : V → V) :
    cost G b p ≤ G.vs.length := by
  have h : cost G b p ≤ total G.vs (fun _ => 1) := by
    apply lessTotal
    intro i _
    unfold charge
    split <;> omega
  simpa using h

theorem restoredCount {G : Graph V} {b : V → V} {r s : V} (bb : Pair b r s)
    {D : V → Prop} (dr : D r) (ds : D s) :
    holes G b D = size G (fun i => D i ∧ ¬D (b i)) + 2 := by
  obtain ⟨rs,bb⟩ := bb
  rw [←countTwo (G:=G) rs]
  apply addSize
  · intro i
    unfold part
    grind
  · intro i
    grind

theorem raised {G : Graph V} {b : V → V} (hb : Legal G b)
    {r s : V} (bb : Pair b r s) {D B : V → Prop}
    (dr : D r) (ds : D s) :
    size G (fun i => B i ∨ (¬D i ∧ D (b i))) + 2 ≤
      size G B + holes G b D := by
  rw [restoredCount bb dr ds]
  have h := unionBound (G:=G) (A:=B) (B:=fun i => ¬D i ∧ D (b i))
    (C:=fun i=> B i ∨ (¬D i ∧ D (b i))) (fun _ e => e)
  have inv : size G (fun i => ¬D i ∧ D (b i)) ≤ size G (fun i => D i ∧ ¬D (b i)) := by
    apply imageSize hb.1
    rintro i ⟨nx,d⟩
    exact ⟨d, by rwa [hb.1]⟩
  omega

variable [DecidableEq V]

theorem build {G : Graph V} {b : V → V} {r s : V}
    {T t L a : Nat} {d : V → Nat} {K : V → Prop} {W : Nat}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    (floor : ∀ f, Legal G f → Full f → 2*T < cost G b f)
    (existsM : ∃ f, Legal G f ∧ Full f)
    (cutT : T+1 ≤ 2^L) (cl : Clique G K)
    (time : t+5 ≤ T)
    (light : a * chargeBudget G d (fun i => ¬K i) L t ≤
             6 * 2^L * massAt G d W t) :
    ∃ X D, Layer G a (massAt G d W t) X D ∧ (∀ i, D i → d i ≤ t) := by
  let B := fun i => layer d t i ∨ layer d t (b i)
  let D := fun i => d i ≤ t ∧ ¬ B i
  let X := fun i => B i ∨ (¬ D i ∧ D (b i))
  have back := hb.1
  unfold CliqueCompletion.Inv at back
  have closeB (i : V) : B (b i) ↔ B i := by unfold B; rw [back]; exact or_comm
  have early (i : V) (h : D i) : d i ≤ t := h.1
  have sep (i : V) (h : D i) : ¬X i := by unfold X; exact fun g => g.elim h.2 (fun u => u.1 h)
  have core (i : V) (h : d i ≤ t) : D i ∨ X i := by unfold X D; grind
  have rim (i j : V) (h : D i) (e : G.edge i j) : D j ∨ X j := by
    have := neighbor hb bb dist (Nat.le_trans (early i h) (by omega)) e
    have z := early i h
    have := closeB j
    unfold X D B layer at *
    grind
  have slow (i : V) (h : D i) (hi : part b D i = i) : b i = i ∨ t+5 < d (b i) := by
    have := closeB i
    unfold part D B layer at *
    grind
  obtain ⟨zr,zs⟩ := zeroRoot hb bb dist
  have dr : D r := by
    have := (bb.2 r).mpr (.inl rfl)
    unfold D B layer
    grind
  have ds : D s := by
    have := (bb.2 s).mpr (.inr rfl)
    unfold D B layer
    grind
  have h : size G B ≤ 2 * size G (layer d t) := by
    have i := invSize G hb.1 (layer d t)
    have j := unionBound (G:=G) (A:=layer d t) (B:=fun i => layer d t (b i)) (C:=B)
      (fun _ g => g)
    omega
  have paid (p : V → V) (hp : Legal G p) :
      a * (size G X + 2) ≤ a*holes G p D + 6*massAt G d W t := by
    have loss := deficitBound hb bb hp dist
      (t:=t) (L:=L) (fun f hf ht => by have := floor f hf ht; omega)
      (by omega) (by omega) cl D early slow
    have extra : credit G K D d L t ≤ earlier G d (fun i => ¬K i) L t := by
      apply lessTotal
      intro i _
      apply Nat.mul_le_mul_right
      by_cases g : D i ∧ ¬K i
      · simp [g.1,g.2]
      · rw [no g]; omega
    have sum1 : size G X + 2 ≤ 2 * size G (layer d t) + holes G b D :=
      Nat.le_trans (raised (B:=B) hb bb dr ds) (Nat.add_le_add_right h _)
    have sum2 := Nat.mul_le_mul_right (2^L) sum1
    have sum3 : (size G X+2)*2^L ≤ holes G p D * 2^L +
        chargeBudget G d (fun i => ¬K i) L t := by
      unfold chargeBudget
      grind
    have sum4 := Nat.mul_le_mul_left a sum3
    apply Nat.le_of_mul_le_mul_left (c:=2^L) _ (Nat.pow_pos (by decide))
    grind
  obtain ⟨f,hf,pf⟩ := existsM
  have lower := paid f hf
  have comp := Nat.mul_le_mul_left a (matchedBoundary (X:=X) rim hf pf)
  rw [Nat.mul_add] at lower
  have mb : massAt G d W t ≤ ball G d t := Nat.min_le_left _ _
  exact ⟨X,D,⟨sep,rim,Nat.le_trans mb (boundSize G _),Nat.le_trans mb (subSize core),
                by omega,paid⟩,early⟩

end
end Separator
