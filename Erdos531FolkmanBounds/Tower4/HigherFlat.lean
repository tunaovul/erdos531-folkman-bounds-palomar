module

public import Erdos531FolkmanBounds.Tower4.HigherRun

/-! REPORT7 §5. The dimension induction and Lemma 1. -/

@[expose] public section

namespace Folk

theorem higherFlat : HigherFlat := by
  intro k d hk hd dk flat b S η F hb he hs big
  cases d with
  | zero => omega
  | succ n =>
    have h := budget hk hb (by omega : 1 ≤ n+2) dk he hs
    have m := margins hk hb he hs
    choose G Z cover using fun i => (F i).prepare dk
    let family : Pairs b n → Face k n := fun i => Z i.1 i.2
    obtain ⟨q,N,hq,hn,size,fit,low,gaps⟩ :=
      higher_run h m dk flat (higher_cost hk dk hb he hs) G family big
    exact ⟨q,N,hq,hn,size,fit,fun i =>
      cover i q N _ _ hn (m.input dk) (low i) (fun j => gaps (i,j))⟩

theorem lemma1 : Lemma1 := flatInduction baseFlat higherFlat
#print axioms higherFlat
#print axioms lemma1
end Folk
