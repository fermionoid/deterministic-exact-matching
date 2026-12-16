import Recovery.Support

/-! Compress one side of a tight odd cut to a single vertex. Multiplicities
of parallel crossing edges are added. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

variable {v : V}

def augmentSet (A : V → Prop) (v : V) := fun i => A i ∨ i=v

theorem augmentDivide (nv : ¬A v) : Divide (augmentSet A v) A (fun i=>i=v) :=
  ⟨fun _=>Iff.rfl,by grind⟩

theorem augmentSum (G : Graph V) (nv : ¬A v) (f : V → Nat) :
    selected G (augmentSet A v) f = selected G A f + f v := by
  rw [(augmentDivide nv).sum,selectedAt]

theorem augmentSize (G : Graph V) (nv : ¬A v) :
    size G (augmentSet A v) = size G A + 1 := by
  rw [(augmentDivide nv).count,singleton]

theorem evenOther (h : Divide D A B) (even : EvenNat (size G D))
    (odd : OddNat (size G A)) : OddNat (size G B) := by
  obtain ⟨m,eq⟩ := even
  obtain ⟨k,e⟩ := odd
  have := h.count G
  exact ⟨m-k-1,by omega⟩

theorem Fractional.even (fr : Fractional G D r x) (pos : 0 < r) :
    EvenNat (size G D) := by
  obtain ⟨p,uses⟩ := fr.support pos
  exact pairedEven G p uses.1 D (fun i h=>⟨Ne.symm (fr.other (uses.2 i h)),
    (fr.both (uses.2 i h)).2⟩)

def port (G : Graph V) (x : V → V → Nat) (B : V → Prop) (i : V) :=
  selected G B (x i)

def squash (G : Graph V) (x : V → V → Nat) (A B : V → Prop) (v i j : V) :=
  if A i ∧ A j then x i j
  else if A i ∧ j=v then port G x B i
  else if i=v ∧ A j then port G x B j
  else 0

theorem coreEdge (G : Graph V) (x : V → V → Nat) {i j : V}
    (ai : A i) (aj : A j) : squash G x A B v i j=x i j := by simp [squash,ai,aj]

theorem portOut (G : Graph V) (x : V → V → Nat) {i : V} (ai : A i) (nv : ¬A v) :
    squash G x A B v i v=port G x B i := by simp [squash,ai,nv]

theorem portIn (G : Graph V) (x : V → V → Nat) {i : V} (ai : A i) (nv : ¬A v) :
    squash G x A B v v i=port G x B i := by simp [squash,ai,nv]

theorem squashFrame (fr : Frame G D r x) (h : Divide D A B) (nv : ¬A v)
    (tight : across G x A = r) : Frame G (augmentSet A v) r (squash G x A B v) := by
  constructor
  · intro i j
    have := fr.sym i j
    unfold squash
    grind
  · intro i
    have := fr.diag i
    unfold squash
    grind
  · intro i j e
    unfold squash at e
    unfold augmentSet
    grind
  · intro i u
    rw [augmentSum G nv]
    rcases u with ai|rfl
    · have hi := selectedEq G (Z:=A) (f:=squash G x A B v i) (g:=x i)
        (fun _ aj=>coreEdge G x ai aj)
      rw [hi,portOut G x ai nv]
      exact ((h.sum G (x i)).symm.trans (fr.reg i (h.left i ai)))
    · have hi := selectedEq G (Z:=A) (f:=squash G x A B i i) (g:=port G x B)
        (fun _ aj=>portIn G x aj nv)
      rw [hi,show squash G x A B i i i=0 by simp [squash,nv],Nat.add_zero]
      exact (h.cut fr).symm.trans tight

theorem insideCuts (fr : Frame G D r x) (h : Divide D A B) (nv : ¬A v)
    (tight : across G x A = r) (inA : Inside S A) :
    across G (squash G x A B v) S = across G x S := by
  have su : Inside S (augmentSet A v) := fun _ s=>.inl (inA _ s)
  let y := squash G x A B v
  have out := squashFrame fr h nv tight
  have sd := divideRest (D:=D) (A:=S) (fun i s=>h.left i (inA i s))
  have eq := (divideRest su).cut out
  rw [sd.cut fr]
  rw [eq]
  apply selectedEq
  intro i si
  have e : selected G S (y i) = selected G S (x i) :=
    selectedEq G (fun j sj=>coreEdge G x (inA i si) (inA j sj))
  have le := out.reg i (su i si)
  have ri := fr.reg i (h.left i (inA i si))
  rw [(divideRest su).sum] at le
  rw [sd.sum] at ri
  unfold y at e
  omega

theorem contractOdd (fr : Fractional G D r x) (h : Divide D A B) (nv : ¬A v)
    (odd : OddNat (size G A)) (tight : across G x A=r) :
    Fractional G (augmentSet A v) r (squash G x A B v) := by
  have base := squashFrame fr.toFrame h nv tight
  have away {T : V → Prop} (sub : Inside T (augmentSet A v))
      (nt : ¬T v) (ot : OddNat (size G T)) : r ≤ across G (squash G x A B v) T := by
    have incl : Inside T A := by
      intro i ti
      exact (sub i ti).resolve_right (fun e=>nt (e ▸ ti))
    rw [insideCuts fr.toFrame h nv tight incl]
    exact fr.odd _ (fun i t=>h.left _ (incl i t)) ot
  refine ⟨base,?_⟩
  intro S sub os
  by_cases sv : S v
  · have ed : EvenNat (size G (augmentSet A v)) := by
      obtain ⟨n,e⟩ := odd
      rw [augmentSize G nv]
      exact ⟨n+1,by omega⟩
    rw [(divideRest sub).equal base]
    exact away (fun _ t=>t.1) (fun e=>e.2 sv) (evenOther (divideRest sub) ed os)
  exact away sub sv os

end
end Recovery
