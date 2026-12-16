import Separator.Segment

/-! A proof of the first-contact bound in the deletion-cost formulation.
It uses a minimum augmentable segment instead of ordering the edges of a path. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

theorem Segment.boundary {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (hb : Legal G b) (sg : Segment G b x y S) (i : V) (out : ¬ S i) (si : S (b i)) :
    i = b x ∨ i = b y := by
  have h := sg.ends (b i) si
  have inv := hb.1
  unfold CliqueCompletion.Inv at inv
  unfold part at h
  grind

theorem Segment.root {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (sg : Segment G b x y S) (i : V) (fix : b i = i) (si : S i) :
    i=x ∨ i=y := (sg.ends i si).mp (by simp [part,fix])

theorem Segment.rev {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (sg : Segment G b x y S) : Segment G b y x S :=
  ⟨Ne.symm sg.ne,sg.right,sg.left,fun i h => by rw [sg.ends i h, or_comm], sg.fit⟩

variable [DecidableEq V]

theorem rootContact {G : Graph V} {b : V → V} {r s x y : V}
    {T t : Nat} {d : V → Nat} {S : V → Prop}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    (floor : ∀ f, Legal G f → Full f → 2*(t+5) < cost G b f)
    (sg : Segment G b x y S)
    (rx : b x = x) (oy : b y = y ∨ t+5 < d (b y)) :
    2*(t+5) < size G S := by
  let p := part b (fun i => ¬S i)
  have outside (i : V) (ns : ¬S i) (si : S (b i)) := sg.boundary hb i ns si
  have fixed (i : V) : p i = i ↔ S i ∨ S (b i) ∨ b i=i := by
    unfold p part; grind
  obtain ⟨q,hq,c,holes⟩ := fill b (partLegal hb (fun i => ¬S i))
    (C:=S) (fun i hi => (fixed i).mpr (.inl hi)) sg.fit
  rw [partCheap] at c
  change ∀ i, q i = i ↔ p i = i ∧ ¬S i at holes
  have inv := hb.1
  unfold CliqueCompletion.Inv at inv
  have ne := sg.ne
  have sx := sg.left
  have sy := sg.right
  obtain ⟨rs,fix⟩ := bb
  have root := sg.root
  by_cases ny : b y = y
  · have h : Full q := by
      intro i g
      have sub := (holes i).mp g
      have := fixed i
      have := fix x
      have := fix y
      have := fix i
      have := outside i
      grind
    have := floor q hq h
    omega
  have outy := sg.stop (i:=y) (.inr rfl)
  obtain ⟨a,ha,ax⟩ : ∃ a, (a=r ∨ a=s) ∧ a ≠ x := by
    have := (fix x).mp rx
    rcases this with h|h
    · exact ⟨s,.inr rfl,by grind⟩
    · exact ⟨r,.inl rfl,by grind⟩
  have na : ¬S a := by
    have := root a ((fix a).mpr ha)
    grind
  have pair : Pair q (b y) a := by
    refine ⟨by grind,?_⟩
    intro i
    have := fixed i
    have := holes i
    have := outside i
    grind
  have h := dist.cheap _ _ ⟨hq,a,ha,pair⟩
  have := oy.resolve_left ny
  omega

theorem contact {G : Graph V} {b : V → V} {r s x y : V}
    {T t : Nat} {d : V → Nat} {S : V → Prop}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    (floor : ∀ f, Legal G f → Full f → 2*(t+5) < cost G b f)
    (sg : Segment G b x y S) (small : Minimal G b x y S)
    (dx : b x = x ∨ t+5 < d (b x)) (dy : b y = y ∨ t+5 < d (b y))
    {v : V} (sv : S v) (earliest : d v ≤ T) :
    2*(t+5) < 2*d v + size G S + 2 := by
  by_cases fx : b x = x
  · have := rootContact hb bb dist floor sg fx dy
    omega
  by_cases fy : b y = y
  · have := rootContact hb bb dist floor sg.rev fy dx
    omega
  have out1 := (sg.stop (i:=x) (.inl rfl)).resolve_left fx
  have out2 := (sg.stop (i:=y) (.inr rfl)).resolve_left fy
  let Z := extended b S x y
  have back := hb.1
  unfold CliqueCompletion.Inv at back
  have fw (i : V) (hi : Z i) : Z (b i) := by
    rcases hi with g|h|h
    · by_cases u : i = x ∨ i = y
      · exact .inr (by grind)
      · exact .inl (sg.interior g (by grind) (by grind)).2
    · rw [h,back]; exact .inl sg.left
    · rw [h,back]; exact .inl sg.right
  have closed : Stable Z b := fun i => ⟨fun h => by simpa only [back i] using fw (b i) h, fw i⟩
  have roots (u : V) (h : b u = u) : ¬Z u := by
    have := sg.root u h
    unfold Z extended
    grind
  have nr := roots r ((bb.2 r).mpr (.inl rfl))
  have ns := roots s ((bb.2 s).mpr (.inr rfl))
  obtain ⟨p,ep,cheap,_⟩ := dist.witness v earliest
  obtain ⟨q,z,a,hq,hz,ha,c,holes⟩ := entrance hb bb closed nr ns (v:=v) (.inl sv) ep
  obtain ⟨u,hu,uz,poss⟩ := pass hb sg small out1 out2 hz
  let R := fun i => Z i ∧ i≠u ∧ i≠z
  have available : ∀ i, R i → q i = i := by unfold R; grind
  obtain ⟨f,hf,e,ends⟩ := fill b hq available poss
  have u_in : Z u := .inr hu
  have pair : Pair f u a := by
    refine ⟨by grind,?_⟩
    intro i
    specialize ends i
    unfold R at ends
    grind
  have limit := dist.cheap _ _ ⟨hf,a,ha,pair⟩
  have bound : size G R ≤ size G S + 2 := by
    have ne := sg.ne
    have h := unionBound (G:=G) (A:=S) (B:=fun i => i=b x ∨ i=b y) (C:=R)
      (by intro i hi; exact hi.1)
    have hc := countTwo (G:=G) (x:=b x) (y:=b y) (by grind)
    omega
  have : t+5 < d u := by grind
  change cost G b f ≤ cost G b q + size G R at e
  omega


def credit (G : Graph V) (K S : V → Prop) (d : V → Nat) (L t : Nat) :=
  earlier G d (fun i => S i ∧ ¬K i) L t

omit [DecidableEq V] in
theorem creditMono (G : Graph V) (K : V → Prop) (d : V → Nat) (L t : Nat)
    {R S : V → Prop} (sub : ∀ i, R i → S i) : credit G K R d L t ≤ credit G K S d L t := by
  apply lessTotal
  intro i _
  apply Nat.mul_le_mul_right
  by_cases ri : R i ∧ ¬K i
  · simp [ri.1, ri.2, sub i ri.1]
  · rw [no ri]; omega

omit [DecidableEq V] in
theorem creditAdd (G : Graph V) (K : V → Prop) (d : V → Nat) (L t : Nat)
    {R S U : V → Prop} (cover : ∀ i, U i ↔ R i ∨ S i) (dis : ∀ i, R i → ¬S i) :
    credit G K U d L t = credit G K R d L t + credit G K S d L t := by
  unfold credit earlier
  rw [←addTotal]
  apply changeTotal
  intro i _
  simp only [cover i]
  by_cases h : R i
  · simp [h,dis i h]
  · simp [h]

theorem segmentCost {G : Graph V} {b : V → V} {r s x y : V}
    {T t L : Nat} {d : V → Nat} {S K : V → Prop}
    (hb : Legal G b) (bb : Pair b r s) (dist : Distances G b r s T d)
    (floor : ∀ f, Legal G f → Full f → 2*(t+5) < cost G b f)
    (smallT : t ≤ T) (cutT : t+1 ≤ 2^L)
    (sg : Segment G b x y S) (cl : Clique G K)
    (all : ∀ v, S v → d v ≤ t)
    (dx : b x = x ∨ t+5 < d (b x)) (dy : b y = y ∨ t+5 < d (b y)) :
    2^L ≤ 8 * credit G K S d L t := by
  obtain ⟨R,sg',small,sub⟩ := reduceSegment sg
  have first (i : V) (hi : R i) :=
    contact hb bb dist floor sg' small dx dy hi (Nat.le_trans (all i (sub i hi)) smallT)
  have enough := volume hb sg' small cl
  let n := size G R
  let o := size G (fun i => R i ∧ ¬K i)
  have ample : 0 < n ∧ n ≤ 8*o := by
    have := first x sg'.left
    have := all x sg.left
    unfold n o
    omega
  have point (i : V) : one (R i ∧ ¬K i) * 2^L ≤
      n * (one (R i ∧ ¬K i) * ageWeight L (d i) t) := by
    by_cases h : R i ∧ ¬K i
    · have a := all i (sub i h.1)
      have b1 : 2*(t+1-d i) ≤ n := by
        have := first i h.1
        unfold n
        omega
      simp only [ageWeight,yes h, yes a, Nat.one_mul]
      exact Nat.le_trans (coverDyad _ (by omega) (by omega)) (Nat.mul_le_mul_right _ b1)
    · simp [h]
  have count : o * 2^L ≤ n * credit G K R d L t := by
    unfold o size mass credit earlier
    rw [←totalMul,←mulTotal]
    exact lessTotal (fun i _ => point i)
  have left := Nat.mul_le_mul_right (2^L) ample.2
  have right := Nat.mul_le_mul_left 8 count
  have c : n*2^L ≤ n*(8*credit G K R d L t) := by
    rw [Nat.mul_assoc] at left
    exact Nat.le_trans left (by rwa [Nat.mul_left_comm 8 n] at right)
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left c ample.1)
      (Nat.mul_le_mul_left _ (creditMono G K d L t sub))

end
end Separator
