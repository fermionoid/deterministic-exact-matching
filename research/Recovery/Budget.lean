import Recovery.Plan

/-! At most one remaining component can exceed half the parent size.
All the others are charged one fewer level of the logarithmic budget. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

theorem freeComponent (sd : Stable D b) (v : V) :
    FreePart G b D (comp G D v) := by
  intro f hf out
  have st := preserves hf sd out
  have fw (i : V) (e : comp G D v i) : comp G D v (f i) :=
    Walk.step e ((hf.1.2 i).resolve_left (hf.2 i)) ((st i).mpr (walkEnds e).2)
  intro i
  exact ⟨fun e=>by simpa only [hf.1.1 i] using fw (f i) e,fw i⟩

theorem freeStable (fr : FreePart G b D A) (hb : PM G b) : Stable A b :=
  fr b hb (fun _ _=>rfl)

theorem compSub (G : Graph V) (D : V → Prop) (v : V) : Inside (comp G D v) D :=
  fun _ h=>(walkEnds h).2

theorem grouped (hb : PM G b) (D : V → Prop) (sd : Stable D b)
    (each : ∀ A, Connected G A → Inside A D → Stable A b →
      Describe G o b s a j A (r*size G A)) :
    Describe G o b s a j D (r*size G D) := by
  by_cases h : ∃ v, D v
  case neg =>
    have eq : D = fun _=>False := funext fun i=>propext (iff_of_false (fun d=>h ⟨i,d⟩) id)
    exact DescribedSmall (by simp [eq,size,mass])
  obtain ⟨v,dv⟩ := h
  let A := comp G D v
  let B := rest D A
  have av : A v := Walk.refl dv
  have sep : Divide D A B := divideRest (compSub G D v)
  have fr := freeComponent (G:=G) sd v
  have st := freeStable fr hb
  have small : size G B < size G D := shrinkSize sep.right dv (fun m=>m.2 av)
  have right := grouped hb B (restStable sd st)
    (fun F c inc=>each F c (inc.thenIn sep.right))
  have left := each A (connComp G D v) sep.left st
  rw [sep.count,Nat.mul_add]
  exact describeSplit sep fr left right
termination_by size G D

def rate (L h : Nat) := 576*h+2*(L+1)

theorem smallerLevel {z h : Nat} (pos : 0 < z) (le : z ≤ 2^h) :
    ∃ l, l ≤ h ∧ z ≤ 2^l ∧ 2^(h+1) ≤ 2^(h+2-l)*z := by
  obtain ⟨l,bound,minimal⟩ := leastNat (fun i=>z ≤ 2^i) le
  have lh := minimal _ le
  refine ⟨l,lh,bound,?_⟩
  have near : 2^l ≤ 2*z := by
    cases l with
    | zero => simp; omega
    | succ i =>
      have no : ¬z≤2^i := fun h=>by have := minimal i h; omega
      rw [Nat.pow_succ]; omega
  have power : 2^(h+1) = 2^(h+1-l)*2^l := by
    rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have more : 2^(h+2-l) = 2^(h+1-l)*2 := by
    rw [show h+2-l=(h+1-l)+1 by omega,Nat.pow_succ]
  rw [power,more,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ near

theorem payHeavy {z h l m w t : Nat} (L : Nat) (lh : l≤h)
    (sum : m=w+z) (part : t≤z) :
    192*(h+2-l+1)*z + (rate L (h+1)*w + rate L l*t) ≤ rate L (h+1)*m := by
  have diff : 192*(h+2-l+1)+rate L l ≤ rate L (h+1) := by unfold rate; omega
  have u := Nat.mul_le_mul_right z diff
  rw [Nat.add_mul] at u
  have v := Nat.mul_le_mul_left (rate L l) part
  rw [sum,Nat.mul_add (rate L (h+1)) w z]
  omega

theorem splitBudget {C : V → V → Prop} {h : Nat}
    (hb : PM G b) (sd : Stable D b)
    (split : PinSplit G D a b u P X Z C) (room : size G D ≤ 2^(h+1))
    (smaller : ∀ A, Inside A D → Stable A b → size G A < size G D →
        ∀ l, size G A ≤ 2^l → Describe G o b s a j A (rate L l*size G A)) :
    Describe G o b s a j D (rate L (h+1)*size G D) := by
  let Y := rest (rest D P) (region X Z C)
  have sub : Inside Y D := fun _ t=>t.1.1
  have st0 := restStable sd split.fixed
  have st : Stable Y b := restStable st0 (split.solve.stays hb st0)
  have pos := split.positive
  have ord := split.order
  have rd : size G D ≤ 2^h*2 := by rwa [Nat.pow_succ] at room
  have add : rate L (h+1)=rate L h+576 := by unfold rate; omega
  have light (A : V → Prop) (ya : Inside A Y) (sta : Stable A b)
      (low : ∀ F, Connected G F → Inside F A → 2*size G F ≤ size G D) :
      Describe G o b s a j A (rate L h*size G A) := by
    apply grouped hb A sta
    intro F cf fa sf
    have bound := low F cf fa
    exact smaller F ((fa.thenIn ya).thenIn sub) sf (by omega) h (by omega)
  by_cases has : ∃ v, Y v ∧ size G D < 2*size G (comp G Y v)
  case neg =>
    have all (F : V → Prop) (cf : Connected G F) (fy : Inside F Y) :
        2*size G F ≤ size G D := by
      by_cases e : ∃ i, F i
      · obtain ⟨i,fi⟩ := e
        have le : size G F ≤ size G (comp G Y i) := by
          apply subSize
          intro w fw
          have path := cf i w fi fw
          clear fw
          induction path with
          | refl _ => exact Walk.refl (fy i fi)
          | step _ e t ih => exact Walk.step ih e (fy _ t)
        have : ¬size G D < 2*size G (comp G Y i) :=
          fun h=>has ⟨i,fy i fi,h⟩
        omega
      · have eq : F = fun _=>False :=
          funext fun i=>propext (iff_of_false (fun t=>e ⟨i,t⟩) id)
        simp [eq,size,mass]
    have res := light Y (fun _ h=>h) st all
    have fee := split.price 0 (size G D) (by omega) (by simp)
    apply (describeWall hb sd split fee res).weaken
    have le := Nat.mul_le_mul_left (rate L h) (subSize (G:=G) sub)
    rw [add,Nat.add_mul]; omega
  obtain ⟨v,_,big⟩ := has
  let A := comp G Y v
  let B := rest Y A
  have sep : Divide Y A B := divideRest (compSub G Y v)
  have heavy : size G D < 2*size G A := big
  have bound : 2*size G A+u ≤ 2*size G D :=
    split.limit A (connComp G Y v) sep.left
  have cnt : size G A+size G B ≤ size G D :=
    Nat.le_trans (Nat.le_of_eq (sep.count G).symm) (subSize sub)
  have fr := freeComponent (G:=G) st v
  have sa := freeStable fr hb
  have left := smaller A (sep.left.thenIn sub) sa (by omega) (h+1) (by omega)
  let z := size G D - size G A
  have sum : size G D=size G A+z := by unfold z; omega
  obtain ⟨l,lh,cap,rel⟩ := smallerLevel (z:=z) (h:=h) (by omega) (by omega)
  have fee := split.price (h+2-l) z (by omega) (Nat.le_trans room rel)
  have smallB := smaller B (sep.right.thenIn sub) (restStable st sa) (by omega) l (by omega)
  apply (describeWall hb sd split fee (describeSplit sep fr left smallB)).weaken
  exact payHeavy L lh sum (by omega)

end
end Recovery
