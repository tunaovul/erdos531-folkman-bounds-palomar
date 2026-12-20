module

public import Erdos531FolkmanBounds.Tower4.Autocorrelation
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! REPORT7 §6 line 277. Product over the vertices and opposite faces. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {n P : ℕ}

theorem prod_split {α β : Type} [Fintype α] [DecidableEq α] [CommMonoid β]
    (i : α) (f : Finset α → β) :
    (∏ s, f s) = (∏ s ∈ (univ.erase i).powerset, f s) *
      ∏ s ∈ (univ.erase i).powerset, f (insert i s) := by
  simpa only [insert_erase (mem_univ i),powerset_univ] using
    prod_powerset_insert (notMem_erase i univ) f

theorem erase_head (n : ℕ) : (univ : Finset (Fin (n+1))).erase 0 = univ.image Fin.succ := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

theorem prod_split_head {β : Type} [CommMonoid β] (f : Finset (Fin (n+1)) → β) :
    (∏ s, f s) = (∏ s : Finset (Fin n), f (s.image Fin.succ)) *
      ∏ s : Finset (Fin n), f (insert 0 (s.image Fin.succ)) := by
  have inj : Function.Injective (fun s : Finset (Fin n) => s.image Fin.succ) := by
    intro s t e
    dsimp only at e
    ext i
    simpa using (show i.succ ∈ s.image Fin.succ ↔ i.succ ∈ t.image Fin.succ by rw [e])
  rw [prod_split 0,erase_head,powerset_image,powerset_univ,
    prod_image inj.injOn,prod_image inj.injOn]

variable [NeZero P]
abbrev Dirs (n P : ℕ) := Fin n → ZMod P

def vertices (f : ZMod P → ℝ) (h : Dirs n P) (z : ZMod P) :=
  ∏ s : Finset (Fin n), f (z + ∑ i ∈ s, h i)

def faceMean (f : ZMod P → ℝ) (h : Dirs n P) := cycMean (vertices f h)
def cubeLine (f : ZMod P → ℝ) (h : Tup n) : ℂ :=
  faceMean f (fun i => (h i : ZMod P))

omit [NeZero P] in
theorem vertices_succ (f : ZMod P → ℝ) (h : Dirs (n+1) P) (z : ZMod P) :
    vertices f h z = vertices f (fun i => h i.succ) z *
      vertices f (fun i => h i.succ) (z+h 0) := by
  unfold vertices
  rw [prod_split_head]
  have no (s : Finset (Fin n)) : (0 : Fin (n+1)) ∉ s.image Fin.succ := by simp
  simp only [sum_insert (no _),sum_image (Fin.succ_injective n).injOn,add_assoc]

theorem product_bound {α : Type} (s : Finset α) (g : α → ℝ)
    (h : ∀ x, |g x| ≤ 1) : |∏ x ∈ s, g x| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => h _)

omit [NeZero P] in
theorem vertices_bound {f : ZMod P → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (h : Dirs n P) (z : ZMod P) : |vertices f h z| ≤ 1 :=
  product_bound _ _ (fun _ => hf _)

theorem cyc_bound {f : ZMod P → ℝ} (hf : ∀ z, |f z| ≤ 1) : |cycMean f| ≤ 1 := by
  have a := NeZero.pos P
  rw [cycMean,abs_div,abs_of_pos (by positivity : (0:ℝ)<P),div_le_iff₀ (by positivity),one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s := univ) (fun i _ => hf i)).trans_eq (by simp [ZMod.card])

theorem cubeLine_pd {f : ZMod P → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    SlotPD (cubeLine (n := n) f) := by
  intro h i
  let s := (univ.erase i).powerset
  let g (z : ZMod P) := ∏ t ∈ s, f (z + ∑ j ∈ t, (h j : ZMod P))
  have a (u : ℤ) (t : Finset (Fin n)) (m : t ∈ s) :
      (∑ j ∈ t, (Function.update h i u j : ZMod P)) = ∑ j ∈ t, (h j : ZMod P) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp (mem_powerset.mp m hj)).1]
  have eq : (fun u => cubeLine f (Function.update h i u)) = auto g := by
    funext u
    unfold cubeLine faceMean auto
    congr 2
    funext z
    rw [vertices,prod_split i]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl fun t m => by rw [a u t m]
    apply prod_congr rfl
    intro t m
    have no : i ∉ t := fun k => notMem_erase i univ (mem_powerset.mp m k)
    rw [sum_insert no,a u t m,Function.update_self,add_assoc]
  rw [eq]
  exact auto_adm g (fun z => product_bound _ _ (fun _ => hf _))

def cubeInput {k : ℕ} (hn : 1 ≤ n) (nk : n ≤ k) (f : ZMod P → ℝ)
    (hf : ∀ z, |f z| ≤ 1) : Input k n where
  arity := n
  pos := hn
  dim := le_rfl
  w _ := 1
  wpos _ := le_rfl
  budget := by simpa using nk
  W := cubeLine f
  bounded x := by
    rw [cubeLine,Complex.norm_real,Real.norm_eq_abs]
    exact cyc_bound (vertices_bound hf _)
  pd := cubeLine_pd hf

#print axioms cubeLine_pd
end Folk
