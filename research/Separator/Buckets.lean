import Separator.Scales

/-! Charge all failed radii in one size class at the same scale. The
vertex sum is bounded using only the last ball of the class. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {A U : V → Prop} {d : V → Nat}
  {a m W L j g u : Nat}

theorem windowTotal (G : Graph V) (A : V → Prop) (d : V → Nat) (l : List Nat)
    (f : Nat → Nat → Nat) (h : Nat) (bound : ∀ i, total l (f i) ≤ h) :
    total l (fun t=>total G.vs (fun i=>one (A i)*f (d i) t)) ≤ size G A*h := by
  rw [swapTotal l G.vs (fun t i=>one (A i)*f (d i) t)]
  change _ ≤ total G.vs (fun i=>one (A i))*h
  rw [←totalMul]
  apply lessTotal
  intro i _
  rw [mulTotal]
  exact Nat.mul_le_mul_left _ (bound _)

theorem sumBucket (G : Graph V) (A U : V → Prop) (d : V → Nat) (l : List Nat)
    (nd : l.Nodup) (L W k : Nat) (sa : size G A ≤ W) (su : size G U ≤ 5*W)
    (ok : ∀ t, t∈l → ∀ v, layer d t v → U v)
    (small : ∀ t, t∈l → massAt G d W (t+5) ≤ k) :
    total l (chargeBudget G d A L) ≤ 80*(L+1)*2^L*k := by
  cases top : l.max? with
  | none =>
    rw [List.max?_eq_none_iff.mp top]; simp
  | some t =>
    obtain ⟨lt,bound⟩ := List.max?_eq_some_iff.mp top
    let C := fun v=>d v ≤ t+5
    let P := fun v=>U v ∧ C v
    let B := fun v=>A v ∧ C v
    have pc : size G P ≤ 5*k := by
      by_cases e : W≤k
      · exact Nat.le_trans (subSize (fun _ a=>a.1)) (Nat.le_trans su (Nat.mul_le_mul_left 5 e))
      have s := small t lt
      have h : size G P ≤ ball G d (t+5) := subSize (fun _ a=>a.2)
      unfold massAt at s; omega
    have bc : size G B ≤ k := by
      have h : size G B ≤ ball G d (t+5) := subSize (fun _ a=>a.2)
      have b : size G B ≤ size G A := subSize (fun _ a=>a.1)
      have := small t lt
      unfold massAt at *
      omega
    have young : total l (fun j=>size G (layer d j)) ≤ size G P*5 := by
      refine Nat.le_trans ?_ (windowTotal G P d l (fun u j=>one (j<u ∧ u≤j+5)) 5
        (windowBound l nd))
      apply lessTotal
      intro j hj
      apply lessTotal
      intro i _
      change one (layer d j i) ≤ one (P i)*one (layer d j i)
      by_cases h : layer d j i
      · have le := bound j hj
        have v : P i := ⟨ok j hj i h,by unfold C; unfold layer at h; omega⟩
        simp [v]
      · simp [h]
    have old : total l (earlier G d A L) ≤ size G B*((L+1)*2^L) := by
      refine Nat.le_trans ?_ (windowTotal G B d l (ageWeight L) _ (ageBound l nd L))
      apply lessTotal
      intro j hj
      apply lessTotal
      intro i _
      by_cases v : C i
      · simp [B,v]
      · have le := bound j hj
        have g : ¬d i ≤ j := by unfold C at v; omega
        simp [ageWeight,g]
    have one : total l (fun j=>size G (layer d j)) ≤ 25*k := by omega
    have two := Nat.le_trans old (Nat.mul_le_mul_right ((L+1)*2^L) bc)
    have u : total l (chargeBudget G d A L) =
        2^L*2*total l (fun j=>size G (layer d j)) + 16*total l (earlier G d A L) := by
      unfold chargeBudget; rw [addTotal,mulTotal,mulTotal]
    rw [u]
    have kk := Nat.mul_le_mul_right (2^L*k) (show 50+16*(L+1) ≤ 80*(L+1) by omega)
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ one) (Nat.mul_le_mul_left _ two))
    grind

theorem filterCount {W : Type} (l : List W) (P : W → Prop) :
    mass l P = (l.filter (fun i=>decide (P i))).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : P i <;> simp [mass] at ih <;> simp [mass,h,ih,Nat.add_comm]

theorem bucketBound (G : Graph V) (A U : V → Prop) (d : V → Nat) (l : List Nat)
    (nd : l.Nodup) (L W a g : Nat) (sa : size G A ≤ W) (su : size G U ≤ 5*W)
    (ok : ∀ t, t∈l → ∀ v, layer d t v → U v)
    (bad : ∀ t, t∈l → bin G.vs.length g (massAt G d W (t+5)) →
      3 * 2^L * massAt G d W (t+5) * (g+1) ≤ a * chargeBudget G d A L t) :
    mass l (fun t=>bin G.vs.length g (massAt G d W (t+5))) ≤ scaleLimit a L g := by
  let P := fun t=>bin G.vs.length g (massAt G d W (t+5))
  let Y := l.filter (fun t=>decide (P t))
  let k := G.vs.length / 2^g
  have lower (t : Nat) (ht : t∈Y) : P t := of_decide_eq_true (List.mem_filter.mp ht).2
  have upper (t : Nat) (ht : t∈Y) : massAt G d W (t+5) ≤ k := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm]; exact (lower t ht).1
  have cast (t : Nat) (ht : t∈Y) : t∈l := (List.mem_filter.mp ht).1
  have totalB := sumBucket G A U d Y (nd.filter _) L W k sa su
    (fun t h=>ok t (cast t h)) upper
  have per : total Y (fun _ => (g+1)*(2^L*k)) ≤
      a*total Y (chargeBudget G d A L) := by
    rw [←mulTotal]
    apply lessTotal
    intro t ht
    apply Nat.le_trans _ (bad t (cast t ht) (lower t ht))
    have lim : k < 2*massAt G d W (t+5) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      have e := (lower t ht).2
      rw [Nat.pow_succ] at e
      grind
    have c := Nat.mul_le_mul_left ((g+1)*2^L) (show k ≤ 3*massAt G d W (t+5) by omega)
    grind
  rw [constTotal] at per
  rw [filterCount]
  change Y.length ≤ scaleLimit a L g
  cases y : Y with
  | nil => simp
  | cons t l =>
    have ht : t ∈ Y := by rw [y]; simp
    have pos : 0 < k := by
      have h := (lower t ht).2
      have u := upper _ ht
      by_cases e : massAt G d W (t+5)=0
      · rw [e,Nat.mul_zero] at h; omega
      omega
    rw [←y]
    apply (Nat.le_div_iff_mul_le (by omega : 0<g+1)).mpr
    apply Nat.le_of_mul_le_mul_right (c:=2^L*k) _ (Nat.mul_pos (Nat.two_pow_pos _) pos)
    have := Nat.le_trans per (Nat.mul_le_mul_left a totalB)
    grind

end
end Separator
