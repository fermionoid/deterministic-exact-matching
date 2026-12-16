import Recovery.Shore

/-! The weighted bound for a tight cut follows by gluing the two sides at
each crossing edge of positive multiplicity. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

variable {i j : V} {q : V → V} {u w : V → Nat}

def stick (A : V → Prop) (i j : V) (p q : V → V) (v : V) :=
  if v=i then j else if v=j then i else if A v then p v else q v

/-- Both sides cover their shore except for the chosen endpoints. -/
theorem glue (fr : Frame G D r x) (h : Divide D A B)
    (ai : A i) (bj : B j) (cross : 0 < x i j)
    (hp : Partial A x i p) (hq : Partial B x j q) :
    ∃ f, Covers D x f ∧ bill G D f c =
      bill G (exceptOne A i) p c + bill G (exceptOne B j) q c + c i j+c j i := by
  let f := fun v => if D v then stick A i j p q v else v
  have sep := h.sep
  have ne := fr.other cross
  have fi : f i=j := by simp [f,stick,h.left i ai]
  have fj : f j=i := by simp [f,stick,h.right j bj,Ne.symm ne]
  have la (v : V) (e : exceptOne A i v) : f v=p v := by
    have x := h.left v e.1
    unfold exceptOne at e
    unfold f stick; grind
  have rb (v : V) (e : exceptOne B j v) : f v=q v := by
    have x := h.right v e.1
    unfold exceptOne at e
    unfold f stick; grind
  have both (v : V) (dv : D v) : f (f v)=v ∧ 0 < x v (f v) := by
    by_cases vi : v=i
    · subst v; rw [fi,fj]; exact ⟨rfl,cross⟩
    by_cases vj : v=j
    · subst v; rw [fj,fi,fr.sym]; exact ⟨rfl,cross⟩
    rcases (h.eqv v).mp dv with e|e
    · have a : exceptOne A i v := ⟨e,vi⟩
      rw [la v a,la _ ((hp.2 v).mpr a)]
      exact ⟨hp.1.1 v,hp.1.2 v a⟩
    · have a : exceptOne B j v := ⟨e,vj⟩
      rw [rb v a,rb _ ((hq.2 v).mpr a)]
      exact ⟨hq.1.1 v,hq.1.2 v a⟩
  refine ⟨f,⟨?_,fun v d=>(both v d).2⟩,?_⟩
  · intro v
    by_cases dv : D v
    · exact (both v dv).1
    · simp [f,dv]
  · have eq1 : selected G (exceptOne A i) (fun v=>c v (f v)) =
        bill G (exceptOne A i) p c := selectedEq G (by intro v v'; rw [la v v'])
    have eq2 : selected G (exceptOne B j) (fun v=>c v (f v)) =
        bill G (exceptOne B j) q c := selectedEq G (by intro v v'; rw [rb v v'])
    change selected G D (fun v=>c v (f v)) = _
    rw [h.sum,(without ai).sum,(without bj).sum,selectedAt,selectedAt,fi,fj,eq1,eq2]
    omega

theorem chargeEdge (fr : Frame G D r x) (h : Divide D A B)
    (aim : ∀ p, Covers D x p → k ≤ bill G D p c)
    (pu : Prices G A x c k u) (pw : Prices G B x c k w)
    (ai : A i) (bj : B j) :
    x i j*k ≤ x i j*u i + x i j*w j + x i j*c i j + x i j*c j i := by
  by_cases cross : 0 < x i j
  case neg => simp [Nat.eq_zero_of_not_pos cross]
  simp only [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  by_cases gu : u i < k
  case neg => omega
  by_cases gw : w j < k
  case neg => omega
  obtain ⟨p,hp,ep⟩ := pu.take i gu
  obtain ⟨q,hq,eq⟩ := pw.take j gw
  obtain ⟨f,hf,b⟩ := glue (c:=c) fr h ai bj cross hp hq
  rw [ep,eq] at b
  exact Nat.le_trans (aim f hf) (Nat.le_of_eq b)

theorem sumForward (G : Graph V) (x : V → V → Nat) (A B : V → Prop)
    (u : V → Nat) :
    dotOn G A B x (fun i _=>u i)=portBill G A B x u := by
  simp only [dotOn,portBill,port,selRight]

theorem dotSwap (fr : Frame G D r x) (A B : V → Prop) (c : V → V → Nat) :
    dotOn G A B x (fun i j=>c j i)=dotOn G B A x c := by
  unfold dotOn
  rw [selectSwap G A B (fun i j=>x i j*c j i)]
  apply selectedEq; intro j _
  apply selectedEq; intro i _
  rw [fr.sym]

theorem dotExpand (G : Graph V) (h : Divide D A B) (x c : V → V → Nat) :
    dotOn G D D x c = dotOn G A A x c + dotOn G A B x c +
      (dotOn G B A x c + dotOn G B B x c) := by
  unfold dotOn
  simp only [h.sum G,selectedAdd]

theorem dotAdd (G : Graph V) (A B : V → Prop) (x c y : V → V → Nat) :
    dotOn G A B x (fun i j=>c i j+y i j) = dotOn G A B x c + dotOn G A B x y := by
  simp only [dotOn,Nat.mul_add,selectedAdd]

theorem sumCross (fr : Frame G D r x) (h : Divide D A B)
    (aim : ∀ p, Covers D x p → k ≤ bill G D p c)
    (pu : Prices G A x c k u) (pw : Prices G B x c k w)
    (tight : across G x A=r) :
    r*k ≤ portBill G A B x u + portBill G B A x w + dotOn G A B x c + dotOn G B A x c := by
  let a := fun i (_:V) => u i
  let b := fun i (_:V) => w i
  let g := fun i j=>a i j+b j i+c i j+c j i
  have h1 : dotOn G A B x (fun _ _=>k) ≤ dotOn G A B x g := by
    apply selectedLe; intro i ai
    apply selectedLe; intro j bj
    unfold g a b; simp only [Nat.mul_add]
    exact chargeEdge fr h aim pu pw ai bj
  have eq : dotOn G A B x (fun _ _=>k) = r*k := by
    have e := (h.cut fr).symm.trans tight
    simp only [dotOn,selRight,e]
  unfold g at h1
  rw [eq,dotAdd G A B x _ (fun i j=>c j i),dotAdd G A B x _ c,
    dotAdd G A B x a (fun i j=>b j i),dotSwap fr _ _ b,dotSwap fr _ _ c] at h1
  exact (by simpa only [a,b,sumForward] using h1)

theorem tightBound (fr : Frame G D r x) (h : Divide D A B) (ai : A i) (bj : B j)
    (tight : across G x A = r)
    (left : Lower G (augmentSet A j) r (squash G x A B j))
    (right : Lower G (augmentSet B i) r (squash G x B A i)) :
    Lower G D r x := by
  intro c k aim
  obtain ⟨u,pu⟩ := priceList G A x c k
  obtain ⟨w,pw⟩ := priceList G B x c k
  have ua := portEstimate fr h (h.rev.sep j bj) tight pu left
  have wb := portEstimate fr h.rev (h.sep i ai) ((h.equal fr).symm.trans tight) pw right
  have bound := sumCross fr h aim pu pw tight
  rw [dotExpand G h]
  omega

end
end Recovery
