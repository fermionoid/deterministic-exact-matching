import Separator.Weights

/-! A layer simultaneously controlling its boundary and the cost of earlier levels. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def layer (d : V → Nat) (t : Nat) (v : V) := t < d v ∧ d v ≤ t+5

def ageWeight (L n t : Nat) := one (n ≤ t) * dyad L (t+1-n)

def earlier (G : Graph V) (d : V → Nat) (A : V → Prop) (L t : Nat) :=
  total G.vs (fun v => one (A v) * ageWeight L (d v) t)

theorem ageBound (l : List Nat) (nd : l.Nodup) (L u : Nat) :
    total l (ageWeight L u) ≤ (L+1)*2^L := by
  have h (k : Nat) : mass l (fun i => u ≤ i ∧ i+1-u ≤ k) ≤ 1*k := by
    rw [Nat.one_mul]
    apply Nat.le_trans _ (massWindow l nd u k)
    exact lessTotal (fun i _ => by
      by_cases e : u ≤ i ∧ i+1-u ≤ k
      · rw [yes e, yes (show u ≤ i ∧ i < u+k by omega)]; exact Nat.le_refl _
      · rw [no e]; omega)
  unfold ageWeight
  simpa using weightedRanks l (fun i => u ≤ i) (fun i => i+1-u) 1 L h

theorem windowBound (l : List Nat) (nd : l.Nodup) (u : Nat) :
    total l (fun i => one (i < u ∧ u ≤ i+5)) ≤ 5 := by
  apply Nat.le_trans _ (massWindow l nd (u-5) 5)
  exact lessTotal (fun i _ => by
    by_cases e : i < u ∧ u ≤ i+5
    · rw [yes e, yes (show u-5 ≤ i ∧ i < u-5+5 by omega)]; exact Nat.le_refl _
    · rw [no e]; omega)

theorem weightedSwap (G : Graph V) (d : V → Nat) (A : V → Prop) (W b L : Nat)
    (l : List Nat) (f : Nat → Nat → Nat) (c : Nat)
    (pos : 1 ≤ b) (cap : size G A ≤ b*W)
    (early : ∀ i j, j+5 < i → f i j = 0)
    (bound : ∀ i, total l (f i) ≤ c) :
    total l (fun j =>
      total G.vs (fun v => one (A v) * f (d v) j) * dyad L (massAt G d W (j+5))) ≤
      c*(b*(L+1)*2^L) := by
  have eq (j : Nat) :
      total G.vs (fun v => one (A v) * f (d v) j) * dyad L (massAt G d W (j+5)) =
      total G.vs (fun v => one (A v) * f (d v) j * dyad L (massAt G d W (j+5))) :=
    (totalMul _ _ _).symm
  simp only [eq]
  rw [swapTotal l G.vs (fun j v => one (A v) * f (d v) j *
        dyad L (massAt G d W (j+5)))]
  apply Nat.le_trans _ (Nat.mul_le_mul_left c (vertexRanks G d A W b L pos cap))
  rw [← mulTotal]
  apply lessTotal
  intro v _
  by_cases av : A v
  · simp only [yes av,Nat.one_mul]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (bound (d v)))
    rw [← totalMul]
    apply lessTotal
    intro j _
    by_cases he : j+5 < d v
    · simp [early _ _ he]
    · exact Nat.mul_le_mul_left _ (antitone L (mass_mono G d W (by omega)))
  · simp [av]

theorem chargeLayer (G : Graph V) (d : V → Nat) (A U : V → Prop)
    (W L : Nat) (l : List Nat) (nd : l.Nodup)
    (sa : size G A ≤ W) (su : size G U ≤ 5*W)
    (ok : ∀ j, j ∈ l → ∀ i, layer d j i → U i)
    (lpos : 1 ≤ L) :
    total l (fun j =>
      (2^L * 2 * size G (layer d j) + 16 * earlier G d A L j) *
       dyad L (massAt G d W (j+5))) ≤ 164*L*L*2^L*2^L := by
  have young := weightedSwap G d U W 5 L l (fun i j => one (j < i ∧ i ≤ j+5)) 5
      (by decide) su (by intro i j h; simp [show ¬i ≤ j+5 by omega]) (windowBound l nd)
  have older := weightedSwap G d A W 1 L l (ageWeight L) ((L+1)*2^L)
      (by decide) (by simpa) (by
         intro i j h
         simp [ageWeight, show ¬i ≤ j by omega]) (ageBound l nd L)
  have ys (j : Nat) (hj : j ∈ l) : size G (layer d j) =
      total G.vs (fun v => one (U v) * one (j < d v ∧ d v ≤ j+5)) := by
    apply changeTotal
    intro i _
    change one (layer d j i) = one (U i) * one (layer d j i)
    by_cases g : layer d j i
    · simp [ok j hj i g]
    · simp [g]
  have aux : total l (fun j => size G (layer d j) * dyad L (massAt G d W (j+5))) ≤
       5*(5*(L+1)*2^L) := by
    apply Nat.le_trans _ young
    apply lessTotal
    intro j hj
    rw [ys j hj]; exact Nat.le_refl _
  simp only [Nat.add_mul, Nat.mul_assoc, addTotal, mulTotal]
  have coeff : 2^L * (2 * (5*(5*(L+1)*2^L))) +
      16*((L+1)*2^L*(1*(L+1)*2^L)) ≤ 164*L*L*2^L*2^L := by
    have a : L+1 ≤ 2*L := by omega
    have b : (L+1)*(L+1) ≤ (2*L)*(2*L) := Nat.mul_le_mul a a
    have c : L ≤ L*L := by simpa using Nat.mul_le_mul_right L lpos
    have k : 50*(L+1)+16*((L+1)*(L+1)) ≤ 164*L*L := by grind
    have w := Nat.mul_le_mul_right (2^L*2^L) k
    grind
  conv at coeff => rhs; simp only [Nat.mul_assoc]
  apply Nat.le_trans _ coeff
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ aux))
    (Nat.mul_le_mul_left _ older)


def timeCap (a L : Nat) := 256*a*L*L

def chargeBudget (G : Graph V) (d : V → Nat) (A : V → Prop) (L t : Nat) :=
  2^L * 2 * size G (layer d t) + 16 * earlier G d A L t

theorem averaging (G : Graph V) (d : V → Nat) (A U : V → Prop)
    {a W L : Nat} (big : a ≥ 4) (lpos : 1 ≤ L)
    (card : G.vs.length ≤ 2^L) (wp : 0 < W) (sa : size G A ≤ W) (su : size G U ≤ 5*W)
    (j : Nat) (bulk : ∀ v, ¬U v → j ≤ d v ∧ d v ≤ j+1)
    (init : ∃ x, d x = 0) :
    ∃ t, t+5 ≤ timeCap a L ∧
         a * chargeBudget G d A L t ≤ 6 * 2^L * massAt G d W t := by
  have pos1 := Nat.mul_le_mul big (Nat.mul_le_mul lpos lpos)
  simp only [Nat.one_mul,←Nat.mul_assoc] at pos1
  let M := a*L*L
  have mg : M ≥ 4 := by change a*L*L ≥ 4; grind
  let s := if j > 128*M then 0 else 128*M+1
  let l := List.range' s (120*M)
  have within (i : Nat) (hi : i ∈ l) :
      i+5 ≤ timeCap a L ∧ (i+5 < j ∨ j+1 ≤ i) := by
    have hi' : s ≤ i ∧ i < s+120*M := List.mem_range'_1.mp hi
    have eq : timeCap a L = 256*M := by unfold timeCap M; grind
    unfold s at hi'
    split at hi' <;> omega
  have ok (i : Nat) (hi : i ∈ l) (v : V) (h : layer d i v) : U v := by
    have := (within i hi).2
    by_cases hv : U v
    · exact hv
    · have := bulk v hv
      unfold layer at h
      omega
  have charge := chargeLayer G d A U W L l (List.nodup_range' 1) sa su ok lpos
  let P := 2^L
  have pp : 0 < P := Nat.pow_pos (by decide)
  have claim : ∃ t, t ∈ l ∧
        a * chargeBudget G d A L t ≤ 3 * P * massAt G d W (t+5) := by
    by_cases yes : ∃ t, t ∈ l ∧
        a * chargeBudget G d A L t ≤ 3 * P * massAt G d W (t+5)
    · exact yes
    have high :
        total l (fun _ => 3*P*P) ≤
        2*a*total l (fun i => chargeBudget G d A L i * dyad L (massAt G d W (i+5))) := by
      rw [←mulTotal]
      apply lessTotal
      intro i hi
      have bad : 3 * P * massAt G d W (i+5) ≤ a * chargeBudget G d A L i :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun ge => yes ⟨i,hi,ge⟩))
      have upper : massAt G d W (i+5) ≤ 2^L := by
        have h : ball G d (i+5) ≤ 2^L := Nat.le_trans (boundSize G _) card
        exact Nat.le_trans (Nat.min_le_left _ _) h
      have lower : 1 ≤ massAt G d W (i+5) := by
        obtain ⟨x,hx⟩ := init
        have h : 0 < ball G d (i+5) := posSize G (A := fun v => d v ≤ i+5)
          (i := x) (by omega)
        unfold massAt; omega
      have z1 := Nat.mul_le_mul_left (3*P) (coverDyad L lower upper)
      have z2 := Nat.mul_le_mul_right (2*dyad L (massAt G d W (i+5))) bad
      change 3*2^L*2^L ≤ _
      unfold P at *
      grind
    rw [constTotal] at high
    have len : l.length = 120*M := List.length_range'
    rw [len] at high
    have all := Nat.le_trans high (Nat.mul_le_mul_left (2*a) charge)
    have positive : 0 < M*P*P := Nat.mul_pos (Nat.mul_pos (by omega) pp) pp
    have absurd : 360*(M*P*P) ≤ 328*(M*P*P) := by
      unfold M P at *
      grind
    omega
  obtain ⟨i,hi,budget⟩ := claim
  have grow : massAt G d W (i+5) ≤ massAt G d W i + size G (layer d i) := by
    have h : ball G d (i+5) ≤ ball G d i + size G (layer d i) := by
      apply unionBound
      intro v hv
      unfold layer
      omega
    unfold massAt
    omega
  have inc : 2 * size G (layer d i) ≤ massAt G d W (i+5) := by
    have lt : 4 * (P*2*size G (layer d i)) ≤ a * chargeBudget G d A L i :=
      Nat.mul_le_mul big (Nat.le_add_right _ _)
    have hn : P * (8*size G (layer d i)) ≤ P * (3*massAt G d W (i+5)) := by
      have step := Nat.le_trans lt budget
      grind
    have := Nat.le_of_mul_le_mul_left hn pp
    omega
  have small : massAt G d W (i+5) ≤ 2*massAt G d W i := by omega
  refine ⟨i,(within i hi).1,Nat.le_trans budget ?_⟩
  have := Nat.mul_le_mul_left (3*P) small
  change _ ≤ 6*P*massAt G d W i
  grind

end
end Separator
