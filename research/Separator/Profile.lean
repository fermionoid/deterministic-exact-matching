import Separator.Buckets

/-! Select a radius whose boundary and deficit are small relative to
the amount of progress and its binary scale. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {A U : V → Prop} {d : V → Nat}
  {a m W L j g u : Nat}

theorem localScale (a L g : Nat) (abig : 4*(L+1) ≤ a) (le : g ≤ L) :
    4 ≤ a/(g+1) ∧ a/(g+1) ≤ a ∧ a ≤ 2*(g+1)*(a/(g+1)) := by
  have e : 4 ≤ a/(g+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨e,Nat.div_le_self _ _,?_⟩
  have gt := (Nat.div_lt_iff_lt_mul (by omega : 0<g+1)).mp
     (show a/(g+1) < a/(g+1)+1 by omega)
  have h := Nat.mul_le_mul_right (g+1) (show a/(g+1)+1 ≤ 2*(a/(g+1)) by omega)
  grind

theorem profileAverage (G : Graph V) (d : V → Nat) (A U : V → Prop)
    {a W L j : Nat} (big : 4*(L+1) ≤ a)
    (card : G.vs.length ≤ 2^L) (wp : 0 < W) (width : 2^j*W ≤ G.vs.length)
    (sa : size G A ≤ W) (su : size G U ≤ 5*W)
    (w : Nat) (bulk : ∀ v, ¬U v → w ≤ d v ∧ d v ≤ w+1)
    (init : ∃ x, d x = 0) :
    ∃ g t, j ≤ g ∧ g ≤ L ∧ t+5 ≤ endTime a L j ∧
      2^g*massAt G d W t ≤ G.vs.length ∧
      a/(g+1) * chargeBudget G d A L t ≤ 6 * 2^L * massAt G d W t := by
  let b := allowance a L j
  let s := if w > b+5 then 0 else b+7
  let l := List.range' s (b+1)
  have within (i : Nat) (hi : i ∈ l) :
      i+5 ≤ endTime a L j ∧ (i+5 < w ∨ w+1 ≤ i) := by
    have hi' : s ≤ i ∧ i < s+(b+1) := List.mem_range'_1.mp hi
    change i+5 ≤ 2*b+20 ∧ _
    unfold s at hi'
    split at hi' <;> omega
  have ok (i : Nat) (hi : i ∈ l) (v : V) (h : layer d i v) : U v := by
    have := (within i hi).2
    by_cases hv : U v
    · exact hv
    · have := bulk v hv
      unfold layer at h
      omega
  let P := 2^L
  have pp : 0 < P := Nat.two_pow_pos L
  have claim : ∃ i g, i ∈ l ∧ j ≤ g ∧ g ≤ L ∧ bin G.vs.length g (massAt G d W (i+5)) ∧
        a * chargeBudget G d A L i ≤ 3 * P * massAt G d W (i+5)*(g+1) := by
    apply Classical.byContradiction
    intro none
    have cnt : l.length ≤ allowance a L j := by
      apply tally (U:=fun i=>massAt G d W (i+5)) _ _ card
      · intro g jg gl
        apply bucketBound G A U d l (List.nodup_range' 1) L W a g sa su ok
        intro i hi ig
        exact Nat.le_of_not_gt (fun e=>none ⟨i,g,hi,jg,gl,ig,Nat.le_of_lt e⟩)
      · intro i _
        obtain ⟨x,hx⟩ := init
        have h : 0 < ball G d (i+5) :=
          posSize G (A:=fun v=>d v≤i+5) (i:=x) (by omega)
        unfold massAt;omega
      · exact fun _ _=>Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ W)) width
    have len : l.length=b+1 := List.length_range'
    change l.length ≤ b at cnt
    omega
  obtain ⟨i,g,hi,jg,gl,member,budget⟩ := claim
  let α := a/(g+1)
  have ag : 4≤α := (localScale a L g big gl).1
  have enough : α*chargeBudget G d A L i ≤ 3*P*massAt G d W (i+5) := by
    apply Nat.le_of_mul_le_mul_right (c:=g+1) _ (by omega)
    rw [Nat.mul_right_comm α]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) budget
  have grow : massAt G d W (i+5) ≤ massAt G d W i + size G (layer d i) := by
    have h : ball G d (i+5) ≤ ball G d i + size G (layer d i) := by
      apply unionBound
      intro v hv
      unfold layer; omega
    unfold massAt
    omega
  have inc : 2 * size G (layer d i) ≤ massAt G d W (i+5) := by
    have lt : 4 * (P*2*size G (layer d i)) ≤ α * chargeBudget G d A L i :=
      Nat.mul_le_mul ag (Nat.le_add_right _ _)
    have hn : P * (8*size G (layer d i)) ≤ P * (3*massAt G d W (i+5)) := by
      have step := Nat.le_trans lt enough
      grind
    have := Nat.le_of_mul_le_mul_left hn pp
    omega
  have small : massAt G d W (i+5) ≤ 2*massAt G d W i := by omega
  have v := Nat.mul_le_mul_left (2^g) (mass_mono G d W (show i≤i+5 by omega))
  refine ⟨g,i,jg,gl,(within i hi).1,Nat.le_trans v member.1,Nat.le_trans enough ?_⟩
  have := Nat.mul_le_mul_left (3*P) small
  change _ ≤ 6*P*massAt G d W i
  grind

end
end Separator
