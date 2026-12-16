import Robust.Snapshots

/-! A product of two independent tours is itself certified. One side
can be kept at an endpoint while traversing the other. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {Q Z : Int → Prop} {l t v : Int}

def sums (Q Z : Int → Prop) (s : Int) := ∃ i j,Q i ∧ Z j ∧ i+j=s

theorem fullOther (part : Divide D A B) (sep : Separate G D A) :
    Separate G D B := by
  intro f hf
  rw [←part.complement]
  exact restStable hf.stable (sep _ hf)

theorem sides (part : Divide D A B) (sep : Separate G D A)
    (hf : OnSet G D f) : OnSet G A f ∧ OnSet G B f :=
  ⟨hf.restrict part.left (sep _ hf),hf.restrict part.right (fullOther part sep _ hf)⟩

theorem combinePartial (part : Divide D A B) (ha : Two G A p x y)
    (hb : OnSet G B f) :
    ∃ g, Two G D g x y ∧ (∀ i,A i → g i=p i) ∧ (∀ i,B i → g i=f i) := by
  let q := Separator.part f B
  have st : Stable A q := by
    intro i
    by_cases bi : B i
    · have n := part.rev.sep i bi
      have h := (hb.2 i bi).2
      have := part.rev.sep _ h
      simp [q,Separator.part,bi,h,n,this]
    · unfold q;rw [part_outside _ _ _ bi]
  let u := pick A q p
  have outside (i : V) (bi : B i) : u i=f i := by
    unfold u;rw [pick_no (part.rev.sep i bi)]
    simp [q,Separator.part,bi,(hb.2 i bi).2]
  have inside (i : V) (ai : A i) : u i=p i := pick_yes ai _ _
  have legal : Legal G u := (pick_ok (partLegal hb.1 B) ha.legal st ha.stable).1
  have fw (i : V) (di : D i) : D (u i) := by
    rcases (part.eqv i).mp di with ai|bi
    · rw [inside i ai];exact part.left _ ((ha.stable i).mpr ai)
    · rw [outside i bi];exact part.right _ (hb.2 i bi).2
  refine ⟨u,⟨legal,fun i=>⟨fun h=>by simpa only [legal.1 i] using fw _ h,fw i⟩,
     part.left _ ha.first,part.left _ ha.second,ha.distinct,?_⟩,inside,outside⟩
  intro i di
  rcases (part.eqv i).mp di with ai|bi
  · rw [inside _ ai];exact ha.holes i ai
  rw [outside i bi]
  have := ha.first
  have := ha.second
  have := part.rev.sep i bi
  exact iff_of_false (hb.2 i bi).1 (by grind)

theorem addPartialPrice (part : Divide D A B) (ha : Two G A p x y)
    (hb : OnSet G B f) (c : Color V) {g : V → V} (hg : Two G D g x y)
    (ga : ∀ i,A i → g i=p i) (gb : ∀ i,B i → g i=f i) :
    amount G D c g = amount G A c p+amount G B c f := by
  have a := amountAgree G c ga
  have b := amountAgree G c gb
  have s := part.valueEq G c g
  have eqA : value G A c g=value G A c p := valueEq _ _ _ ga
  have eqB : value G B c g=value G B c f := valueEq _ _ _ gb
  have := supportedScore c hg.legal hg.stable
  have := supportedScore c ha.legal ha.stable
  have := amountTwice c hb
  omega

theorem nearestGlue (part : Divide D A B) (sep : Separate G D A)
    (best : Nearest G A p q) {g w : V → V}
    (ga : ∀ i,A i → g i=p i)
    (hw : OnSet G D w) (wa : ∀ i,A i → w i=q i) (wb : ∀ i,B i → w i=g i) :
    Nearest G D g w := by
  refine ⟨hw,?_⟩
  intro f hf
  have lb : localChanges G A p f ≤ localChanges G D g f := by
    apply subSize
    exact fun i e=>⟨part.left i e.1,by rw [ga i e.1];exact e.2⟩
  have ub : localChanges G D g w ≤ localChanges G A p q := by
    apply subSize
    intro i e
    have ai := ((part.eqv i).mp e.1).resolve_right (fun b=>e.2 (wb i b))
    exact ⟨ai,by rw [←wa i ai,←ga i ai];exact e.2⟩
  exact Nat.le_trans ub (Nat.le_trans (best.2 _ (sides part sep hf).1) lb)

theorem assembleSnap (part : Divide D A B) (sep : Separate G D A)
    (active : Snapshot G A c Q t) (hold : Attains G B c v) (hv : Z v) :
    Snapshot G D c (sums Q Z) (t+v) := by
  rcases active with hit|⟨p,x,y,q,two,per,val,best,qin⟩
  · exact .inl ⟨_,_,hit,hv,rfl⟩
  obtain ⟨f,hf,vf⟩ := hold
  obtain ⟨g,hg,ga,gb⟩ := combinePartial part two hf
  obtain ⟨w,hw,wa,wb⟩ := OnSet.glue part best.1 hf
  have pay := addPartialPrice part two hf c hg ga gb
  have exactw := amountPart c hw (sep w hw) part
  rw [amountAgree G c wa,amountAgree G c wb,vf] at exactw
  refine .inr ⟨g,x,y,w,hg,?_,by rw [pay,val,vf],nearestGlue part sep best ga hw wa
    (fun i u=>(wb i u).trans (gb i u).symm),⟨_,_,qin,hv,exactw.symm⟩⟩
  intro i di ng
  rcases (part.eqv i).mp di with ai|bi
  · obtain ⟨m,hm,mi⟩ := per i ai (by rwa [←ga i ai])
    obtain ⟨u,hu,ui,_⟩ := OnSet.glue part hm hf
    exact ⟨u,hu,by rw [ui i ai,mi,ga i ai]⟩
  · exact ⟨w,hw,by rw [wb i bi,gb i bi]⟩

theorem oppositeAmount (hf : OnSet G D f) (c : Color V) :
    2*(amount G D (opposite c) f + amount G D c f) = size G D := by
  have := oppositeValue hf c
  have := amountTwice (opposite c) hf
  have := amountTwice c hf
  omega

theorem bestLocal (s : Color V) (hf : OnSet G D f) :
    ∃ q, OnSet G D q ∧ ∀ p,OnSet G D p → amount G D s q ≤ amount G D s p := by
  obtain ⟨k,⟨q,hq,v⟩,lo⟩ := leastNat (fun k=>∃ p,OnSet G D p ∧ value G D s p=k)
    (n:=value G D s f) ⟨f,hf,rfl⟩
  refine ⟨q,hq,?_⟩
  intro p hp
  have := lo _ ⟨p,hp,rfl⟩
  unfold amount;omega

theorem splitMinimum (part : Divide D A B) (sep : Separate G D A)
    (hp : OnSet G D p) (best : ∀ q,OnSet G D q → amount G D s p ≤ amount G D s q) :
    ∀ q,OnSet G A q → amount G A s p ≤ amount G A s q := by
  intro q hq
  obtain ⟨g,hg,ga,gb⟩ := OnSet.glue part hq (sides part sep hp).2
  have compare := best _ hg
  rw [amountPart s hp (sep _ hp) part,amountPart s hg (sep _ hg) part,
      amountAgree G s ga,amountAgree G s gb] at compare
  omega


theorem swapSums (Q Z : Int → Prop) : sums Q Z=sums Z Q := by
  funext i; apply propext
  constructor
  · rintro ⟨x,y,q,z,e⟩;exact ⟨y,x,z,q,by omega⟩
  · rintro ⟨x,y,q,z,e⟩;exact ⟨y,x,z,q,by omega⟩

theorem Tour.together (part : Divide D A B) (sep : Separate G D A)
    (left : Tour G A c Q) (right : Tour G B c Z) :
    Tour G D c (sums Q Z) := by
  have side := fullOther part sep
  constructor
  · rintro _ ⟨u,v,l,r,rfl⟩
    exact attainJoin part (left.sound u l) (right.sound v r)
  · intro p s hp sig best
    have lb := left.extreme p s (sides part sep hp).1 sig (splitMinimum part sep hp best)
    have rb := right.extreme p s (sides part sep hp).2 sig (splitMinimum part.rev side hp best)
    exact ⟨_,_,lb,rb,(amountPart _ hp (sep p hp) part).symm⟩
  · intro p q hp hq v low high
    obtain ⟨pa,pb⟩ := sides part sep hp
    obtain ⟨qa,qb⟩ := sides part sep hq
    obtain ⟨u,hu,bestA⟩ := bestLocal (opposite c) pa
    obtain ⟨w,hw,bestB⟩ := bestLocal c qb
    have a := left.extreme u (opposite c) hu ⟨.inr rfl⟩ bestA
    have b := right.extreme w c hw ⟨.inl rfl⟩ bestB
    have eq1 := amountPart c hp (sep _ hp) part
    have eq2 := amountPart c hq (sep _ hq) part
    by_cases before : v ≤ amount G A c u + amount G B c w
    · have le := bestB p pb
      have snap := left.passage p u pa hu (v-amount G B c w) (by omega) (by omega)
      have h := assembleSnap part sep snap ⟨w,hw,rfl⟩ b
      rwa [Int.sub_add_cancel] at h
    · have le := bestA q qa
      have := oppositeAmount hu c
      have := oppositeAmount qa c
      have snap := right.passage w q hw qb (v-amount G A c u) (by omega) (by omega)
      have h := assembleSnap part.rev side snap ⟨u,hu,rfl⟩ a
      rwa [Int.sub_add_cancel,swapSums] at h


end
end Robust
