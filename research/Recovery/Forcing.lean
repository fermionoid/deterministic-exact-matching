import Recovery.Pool

/-! A nonoptimal matching has one or two edges which no optimum contains
together. Iterate on the integer deficit. Scores and pin sizes count endpoints. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

variable {b : V → V} {s : Color V}

def FloorCost (G : Graph V) (D : V → Prop) (s : Color V) (b : V → V) (k : Nat) :=
  ∀ f, PM G f → Outside b f D → k ≤ score G s f

def Optimal (G : Graph V) (D : V → Prop) (s : Color V) (b : V → V) :=
  FloorCost G D s b (score G s b)

theorem Optimal.restrict (h : Optimal G D s b) (sub : Inside A D) :
    Optimal G A s b := fun f hf out=>h f hf (restrictOutside sub out)

theorem optimumExists (hb : PM G b) (D : V → Prop) (s : Color V) :
    ∃ k, FloorCost G D s b k ∧ ∃ f, PM G f ∧ Outside b f D ∧ score G s f=k := by
  obtain ⟨k,cost,lo⟩ := leastNat (fun k=>∃ f, PM G f ∧ Outside b f D ∧ score G s f=k)
    (n:=score G s b) ⟨b,hb,fun _ _=>rfl,rfl⟩
  exact ⟨k,fun f hf out=>lo _ ⟨f,hf,out,rfl⟩,cost⟩

theorem forcedIfAllPairs (floor : FloorCost G D s b k)
    (has : ∃ f, PM G f ∧ Outside b f D ∧ score G s f=k)
    (both : ∀ i j, ∃ f, (PM G f ∧ Outside b f D ∧ score G s f=k) ∧
      f i=b i ∧ f j=b j) :
    score G s b ≤ k := by
  obtain ⟨L,pos,ok,touch⟩ := makeList G b _ has both
  have legal (f : V → V) (hf : f ∈ L) := (ok f hf).1
  have fr := poolFrame legal
  have inc : Covers whole (pool L) b := by
    have inv : Inv b := by
      intro i
      obtain ⟨p,hp,hi,hj⟩ := touch i (b i)
      rw [←hj,←hi,(legal p hp).1.1]
    refine ⟨inv,?_⟩
    intro i w
    have := (poolScale legal touch).room i w
    by_cases eq : pool L i (b i)=0
    · rw [eq,Nat.mul_zero] at this; omega
    omega
  let a := G.vs.length + 1
  let t := a*L.length-1
  have mul := Nat.mul_pos (show 0<a by unfold a; omega) pos
  have eq : a*L.length=t+1 := by unfold t; omega
  obtain ⟨y,d,balanced⟩ := residual fr inc (poolScale legal touch) eq
  have pay : t*k ≤ dotOn G whole whole y s.w := by
    apply weighted balanced
    intro f hf
    have each (i : V) : ∃ p, p ∈ L ∧ p i = f i := poolUsed (d.smaller (hf.2 i trivial))
    have legalf : PM G f := by
      refine ⟨⟨hf.1,?_⟩,?_⟩
      · intro i
        obtain ⟨p,hp,e⟩ := each i
        rw [←e]; exact (legal p hp).1.2 i
      · intro i
        obtain ⟨p,hp,e⟩ := each i
        rw [←e]; exact (legal p hp).2 i
    have out : Outside b f D := by
      intro i nd
      obtain ⟨p,hp,e⟩ := each i
      exact e.symm.trans ((ok p hp).2.1 i nd)
    exact Nat.le_trans (floor f legalf out)
      (Nat.le_of_eq (selAll G whole (fun i=>s.w i (f i)) (by simp [whole])).symm)
  have value : dotOn G whole whole (pool L) s.w = L.length*k := by
    rw [poolCost,←constTotal]
    exact changeTotal (fun p hp=>(ok p hp).2.2)
  have h := d.cost G whole s.w
  have c : dotOn G whole whole (mark whole b) s.w = score G s b := by
    rw [markCost G (by intro i; rfl : Stable whole b)]
    exact selAll G whole _ (by simp [whole])
  change a * dotOn G whole whole (pool L) s.w = _ at h
  rw [value,c,Nat.one_mul,←Nat.mul_assoc,eq,Nat.succ_mul] at h
  omega

def chooseTwo (D : V → Prop) (b : V → V) (i j v : V) :=
  D v ∧ ((v=i ∨ v=b i) ∨ (v=j ∨ v=b j))

theorem pairStep (hb : PM G b) (sd : Stable D b) (floor : FloorCost G D s b k)
    (has : ∃ f, PM G f ∧ Outside b f D ∧ score G s f=k)
    (gt : k < score G s b) :
    ∃ P, Inside P D ∧ Stable P b ∧ size G P ≤ 4 ∧ FloorCost G (rest D P) s b (k+2) := by
  have h : ∃ i j, ¬∃ f, (PM G f ∧ Outside b f D ∧ score G s f=k) ∧ f i=b i ∧ f j=b j := by
    apply Classical.byContradiction
    intro neg
    exact Nat.not_le_of_lt gt (forcedIfAllPairs floor has (fun i j=>
      Classical.byContradiction (fun no=>neg ⟨i,j,no⟩)))
  obtain ⟨i,j,bad⟩ := h
  let P := chooseTwo D b i j
  have inv := hb.1.1
  unfold CliqueCompletion.Inv at inv
  refine ⟨P,fun _ a=>a.1,?_,?_,?_⟩
  · intro v
    have := sd v
    unfold P chooseTwo
    grind
  · have h := unionBound (G:=G) (A:=fun v=>v=i ∨ v=b i) (B:=fun v=>v=j ∨ v=b j)
      (C:=P) (fun _ e=>e.2)
    rw [countTwo (Ne.symm (hb.2 i)),countTwo (Ne.symm (hb.2 j))] at h
    exact h
  · intro f hf fo
    have out : Outside b f D := restrictOutside (fun _ v=>v.1) fo
    have ne : score G s f ≠ k := by
      intro eq
      exact bad ⟨f,⟨hf,out,eq⟩,fo i (by simp [rest,P,chooseTwo]),fo j
        (by simp [rest,P,chooseTwo])⟩
    obtain ⟨g,lg,_,eg⟩ := has
    obtain ⟨u,eu⟩ := scoreEven s lg.1
    obtain ⟨v,ev⟩ := scoreEven s hf.1
    have := floor f hf out
    omega


def eitherPart (P Q : V → Prop) (i : V) := P i ∨ Q i

theorem eitherStable (a : Stable A b) (d : Stable B b) :
    Stable (eitherPart A B) b := fun i=>or_congr (a i) (d i)

theorem removeBoth (D A B : V → Prop) : rest D (eitherPart A B)=rest (rest D A) B := by
  funext i; apply propext
  unfold rest eitherPart; grind

theorem twoPerUnit (hb : PM G b) (s : Color V)
    (D : V → Prop) (k : Nat) (sd : Stable D b) (floor : FloorCost G D s b k) :
    ∃ F, Inside F D ∧ Stable F b ∧ size G F + 2*k ≤ 2*score G s b ∧
      Optimal G (rest D F) s b := by
  obtain ⟨v,lv,has⟩ := optimumExists hb D s
  have lo : k ≤ v := by
    obtain ⟨f,hf,fo,e⟩ := has
    rw [←e]; exact floor f hf fo
  by_cases gt : v < score G s b
  case neg =>
    have lim := lv b hb (fun _ _=>rfl)
    have val : score G s b = v := by omega
    refine ⟨fun _=>False,by intro i; simp,by intro i; rfl,?_,?_⟩
    · simp [size,mass]; omega
    · intro f hf fo; rw [val]
      exact lv f hf (restrictOutside (fun _ h=>h.1) fo)
  obtain ⟨P,inc,st,cost,fresh⟩ := pairStep hb sd lv has gt
  obtain ⟨A,sub,sa,price,opt⟩ := twoPerUnit hb s (rest D P) (v+2) (restStable sd st) fresh
  refine ⟨eitherPart P A,fun i e=>e.elim (inc i) (fun ai=>(sub i ai).1),
        eitherStable st sa,?_,?_⟩
  · have cnt : size G (eitherPart P A) ≤ size G P+size G A := unionBound (fun _ h=>h)
    omega
  · rw [removeBoth]; exact opt
termination_by score G s b - k

theorem forceNear {a L : Nat} (hb : PM G b) (sd : Stable D b)
    (close : NearOpt G D a L s b) :
    ∃ F, Inside F D ∧ Stable F b ∧ a*size G F ≤ 2*(L+1)*size G D ∧
      Optimal G (rest D F) s b := by
  obtain ⟨k,lo,f,hf,fo,eq⟩ := optimumExists hb D s
  obtain ⟨F,inc,st,price,opt⟩ := twoPerUnit hb s D k sd lo
  refine ⟨F,inc,st,?_,opt⟩
  have lim := close f hf fo
  rw [eq] at lim
  have h := Nat.mul_le_mul_left a price
  rw [Nat.mul_add,Nat.mul_left_comm a 2,Nat.mul_left_comm a 2] at h
  rw [Nat.mul_assoc 2]
  omega


end
end Recovery


#print axioms Recovery.twoPerUnit
#print axioms Recovery.forceNear
