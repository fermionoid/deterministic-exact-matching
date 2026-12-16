import Separator.Contact

/-! Charge the increase in matching size to disjoint portions of a layer. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def holes (G : Graph V) (p : V → V) (D : V → Prop) :=
  size G (fun i => D i ∧ part p D i = i)

def Sealed (p : V → V) (D S : V → Prop) :=
  ∀ i, S i → D (p i) → S (p i)

theorem keepPart {D S : V → Prop} {p : V → V} (sub : ∀ i, S i → D i)
    (closed : Sealed p D S) {v : V} (sv : S v) : part p D v = part p S v := by
  have := sub v sv
  have := sub (p v)
  have := closed v sv
  unfold part
  grind

theorem sealedRest {D S : V → Prop} {p : V → V}
    (inv : Inv p) (closed : Sealed p D S) : Sealed p D (fun i => D i ∧ ¬S i) := by
  intro i h z
  refine ⟨z,?_⟩
  intro g
  have := closed (p i) g (by rw [inv i]; exact h.1)
  rw [inv i] at this
  exact h.2 this

theorem holesAdd (G : Graph V) {D S : V → Prop} {p : V → V}
    (sub : ∀ i, S i → D i) (inv : Inv p) (closed : Sealed p D S) :
    holes G p D = holes G p S + holes G p (fun i => D i ∧ ¬ S i) := by
  unfold holes
  apply addSize
  · intro i
    by_cases s : S i
    · simp [s, sub i s, keepPart sub closed s]
    by_cases h : D i
    · have eq := keepPart (S:=fun i => D i ∧ ¬ S i) (fun _ h => h.1)
          (sealedRest inv closed) (v:=i) ⟨h,s⟩
      simp [s,h,eq]
    · simp [s,h]
  · intro i
    grind

variable [DecidableEq V]

/-- Start a trace from a base hole which is covered by the other matching.
The piece has either zero gain or just the two internal endpoints. -/
theorem portion {G : Graph V} {b p : V → V}
    (hb : Legal G b) (hp : Legal G p) (D : V → Prop)
    {x : V} (dx : D x) (free : part b D x = x) (busy : part p D x ≠ x) :
    ∃ S : V → Prop, S x ∧ (∀ i, S i → D i) ∧ Sealed b D S ∧ Sealed p D S ∧
      (holes G b S ≤ holes G p S ∨ ∃ y, Segment G b x y S ∧ holes G b S = 2) := by
  let l := G.vs.filter (fun i => decide (D i))
  have mem (i : V) : i ∈ l ↔ D i := by simp [l,G.full]
  have stop (i : V) (di : D i) (q : V → V) : Stop q l i ↔ part q D i = i := by
    unfold Stop part
    rw [mem]
    grind
  obtain ⟨S,y,ne,sx,sy,inside,bclosed,pclosed,e,u⟩ := trace l (G.unique.filter _)
    b p hb.1 hp.1 x ((mem x).mpr dx) ((stop x dx b).mpr free) (mt (stop x dx p).mp busy)
  have sub (i : V) (h : S i) := (mem i).mp (inside i h)
  have cb : Sealed b D S := fun i h g => bclosed i h ((mem _).mpr g)
  have cp : Sealed p D S := fun i h g => pclosed i h ((mem _).mpr g)
  have ends (i : V) (hi : S i) : (part b S i = i ∨ part p S i = i) ↔ i=x ∨ i=y := by
    specialize e i hi
    rw [stop i (sub i hi),stop i (sub i hi),keepPart sub cb hi,keepPart sub cp hi] at e
    exact e
  have excl (i : V) (hi : S i) : ¬(part b S i = i ∧ part p S i = i) := by
    specialize u i hi
    rw [stop i (sub i hi),stop i (sub i hi),keepPart sub cb hi,keepPart sub cp hi] at u
    exact u
  have bx := (keepPart sub cb sx).symm.trans free
  have px : part p S x ≠ x := by rw [←keepPart sub cp sx]; exact busy
  refine ⟨S,sx,sub,cb,cp,?_⟩
  by_cases by' : part b S y = y
  · have eh (i : V) (hi : S i) : part b S i = i ↔ i=x ∨ i=y := by
      have := ends i hi
      grind
    refine .inr ⟨y,⟨ne,sx,sy,eh,p,hp,?_⟩,?_⟩
    · intro i hi
      have u1 := ends i hi
      have u2 := eh i hi
      have u3 := excl i hi
      have ni : part p S i ≠ i := by grind
      unfold part at ni
      grind
    · unfold holes
      apply Eq.trans _ (countTwo (G:=G) ne)
      apply sameSize
      intro i
      by_cases h : S i
      · simp [h,eh i h]
      · grind
  · left
    have py : part p S y = y := ((ends y sy).mpr (.inr rfl)).resolve_left by'
    have le : holes G b S ≤ size G (fun i => i = x) := by
      apply subSize
      rintro i ⟨s,g⟩
      have := ends i s
      grind
    rw [singleton] at le
    have pos : 0 < holes G p S := posSize G (A:=fun i=>S i ∧ part p S i=i) (i:=y) ⟨sy,py⟩
    omega

theorem deficitBound {G : Graph V} {b p : V → V} {r s : V}
    {T t L : Nat} {d : V → Nat} {K : V → Prop}
    (hb : Legal G b) (bb : Pair b r s) (hp : Legal G p)
    (dist : Distances G b r s T d)
    (floor : ∀ f, Legal G f → Full f → 2*(t+5) < cost G b f)
    (smallT : t ≤ T) (cutT : t+1 ≤ 2^L) (cl : Clique G K)
    (D : V → Prop) (early : ∀ i, D i → d i ≤ t)
    (late : ∀ i, D i → part b D i = i → b i = i ∨ t+5 < d (b i)) :
    holes G b D * 2^L ≤ holes G p D * 2^L + 16 * credit G K D d L t := by
  by_cases h : ∃ x, D x ∧ part b D x = x ∧ part p D x ≠ x
  case neg =>
    have le : holes G b D ≤ holes G p D := by
      apply subSize
      rintro i ⟨hi,eq⟩
      exact ⟨hi,by grind⟩
    exact Nat.le_trans (Nat.mul_le_mul_right (2^L) le) (Nat.le_add_right _ _)
  obtain ⟨x,dx,bx,px⟩ := h
  obtain ⟨S,sx,sub,cb,cp,caseS⟩ := portion hb hp D dx bx px
  let R := fun i => D i ∧ ¬S i
  have smaller : size G R < size G D := shrinkSize (A:=R) (fun _ g=> g.1) dx
     (fun g => g.2 sx)
  have early' (i : V) (g : R i) := early i g.1
  have late' (i : V) (g : R i) (fix : part b R i = i) := late i g.1
    ((keepPart (fun _ (a : R _) => a.1) (sealedRest hb.1 cb) g).trans fix)
  have rest := deficitBound hb bb hp dist floor smallT cutT cl R early' late'
  have piece : holes G b S * 2^L ≤ holes G p S * 2^L + 16 * credit G K S d L t := by
    rcases caseS with le|⟨y,sg,sz⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_add_right _ _)
    · have by' := late y (sub y sg.right) ((keepPart sub cb sg.right).trans
        ((sg.ends y sg.right).mpr (.inr rfl)))
      have price := segmentCost hb bb dist floor smallT cutT sg cl
        (fun v hv => early v (sub _ hv)) (late x dx bx) by'
      rw [sz]
      omega
  have ce : credit G K D d L t = credit G K S d L t + credit G K R d L t :=
    creditAdd G K d L t (by unfold R; grind) (by unfold R; grind)
  have be : holes G b D = holes G b S + holes G b R := holesAdd G sub hb.1 cb
  have pe : holes G p D = holes G p S + holes G p R := holesAdd G sub hp.1 cp
  rw [ce,be,pe,Nat.add_mul,Nat.add_mul]
  omega
termination_by size G D

end
end Separator
