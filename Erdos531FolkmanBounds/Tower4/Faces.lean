module

public import Erdos531FolkmanBounds.Tower4.Reindex

/-! Two distinguished variables of a full-arity input. All remaining
variables use the common product distribution. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem Law.push_comp {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (μ : Law α) (f : α → β) (g : β → γ) :
    (μ.push f).push g = μ.push (g ∘ f) := by
  have e : ((μ.push f).push g).wt = (μ.push (g ∘ f)).wt := by
    funext y
    change (∑ b ∈ (μ.supp.image f).filter (fun b => g b = y),
      ∑ x ∈ μ.supp with f x = b, μ.wt x) =
      ∑ x ∈ μ.supp with g (f x) = y, μ.wt x
    let s := μ.supp.filter (fun x => g (f x) = y)
    let t := (μ.supp.image f).filter (fun b => g b = y)
    have m : ∀ x ∈ s, f x ∈ t := by
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ a,b⟩
    rw [← sum_fiberwise_of_maps_to (g := f) m μ.wt]
    apply sum_congr rfl
    intro b hb
    apply sum_congr _ fun _ _ => rfl
    ext x
    simp only [s,mem_filter]
    exact ⟨fun ⟨u,v⟩ => ⟨⟨u,by rw [v]; exact (mem_filter.mp hb).2⟩,v⟩,
      fun ⟨⟨u,_⟩,v⟩ => ⟨u,v⟩⟩
  have s : ((μ.push f).push g).supp = (μ.push (g ∘ f)).supp := image_image
  exact (by
    suffices ∀ a b : Law γ, a.supp = b.supp → a.wt = b.wt → a = b from this _ _ s e
    rintro ⟨a,f,_,_⟩ ⟨b,g,_,_⟩ rfl rfl
    rfl)

theorem Plane.zoom_mul (W : Plane) (a b c d : ℕ) :
    (W.zoom a b).zoom c d = W.zoom (a*c) (b*d) := by
  have h : ∀ V Z : Plane, V.W = Z.W → V.μ = Z.μ → V = Z := by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ rfl rfl
    rfl
  apply h
  · funext x t
    simp [zoom,mul_assoc]
  funext x
  simp only [zoom,Law.push_comp,Nat.cast_mul,mul_assoc]
  congr 1
  funext y
  simp [mul_smul,smul_comm b d]

structure Face (k n : ℕ) where
  wx : ℕ
  wt : ℕ
  wy : Fin n → ℕ
  px : 1 ≤ wx
  pt : 1 ≤ wt
  py : ∀ i, 1 ≤ wy i
  budget : wt + wx + ∑ i, wy i ≤ k
  W : Tup n → Plane
  varies : ∀ y i, Varies (fun t => W (Function.update y i t))

namespace Face
variable {k n : ℕ} (Z : Face k n)

def zoom (q : ℕ) : Face k n where
  wx := Z.wx
  wt := Z.wt
  wy := Z.wy
  px := Z.px
  pt := Z.pt
  py := Z.py
  budget := Z.budget
  W y := (Z.W (stretch Z.wy q y)).zoom (q^Z.wx) (q^Z.wt)
  varies y i := by
    intro x t
    simp only [stretch_update,Plane.zoom]
    exact (Z.varies _ _ _ _).dilate _

theorem zoom_mul (q p : ℕ) : (Z.zoom q).zoom p = Z.zoom (q*p) := by
  have h : ∀ V U : Face k n, V.wx = U.wx → V.wt = U.wt → V.wy = U.wy → V.W = U.W → V = U := by
    rintro ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩ rfl rfl rfl rfl
    rfl
  refine h _ _ rfl rfl rfl ?_
  funext y
  simp only [zoom,stretch_mul,mul_pow,Plane.zoom_mul]

theorem wy_le (i : Fin n) : Z.wy i ≤ k := by
  have := Z.budget
  have := single_le_sum (f := Z.wy) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def gap (N : ℕ) := vecAv N fun y =>
  av N fun x => (Z.W y).R N x - ‖(Z.W y).J N x‖^2

def stat (i : TestKind) (j : Bool) (N : ℕ) := vecAv N fun y => i.stat j (Z.W y) N
theorem gap_eq (N : ℕ) : Z.gap N = Z.stat .R false N - Z.stat .J true N := by
  simp [gap,stat,TestKind.stat,moment,TestKind.eval,av_sub,vec_sub]

theorem change (i : TestKind) (j : Bool) {N M p : ℕ} {s : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hp : 1 ≤ p) (hs : 0 ≤ s) (fit : (p:ℝ)^k*M ≤ s*N) :
    Z.stat i j N ≤ (Z.zoom p).stat i j M + (2*n+22)*s := by
  have a := vec_change hn hm hp hs fit (f := fun y => i.stat j (Z.W y) N)
    (fun y l => i.var_stat (Z.varies y l) hn j) Z.wy Z.wy_le
  have h := Z.budget
  have b : vecAv M (fun y => i.stat j (Z.W (stretch Z.wy p y)) N) ≤
      (Z.zoom p).stat i j M + 22*s := by
    apply vec_loss hm
    intro y
    obtain ⟨a,b⟩ := i.change j (Z.W (stretch Z.wy p y)) hn hm hs
      (fit_pow hp fit (show Z.wx ≤ k by omega)) (fit_pow hp fit (show Z.wt ≤ k by omega))
    exact a.trans ((add_le_add b le_rfl).trans_eq (by rw [add_assoc]; congr 1; ring))
  exact a.trans ((add_le_add b le_rfl).trans_eq (by rw [add_assoc]; congr 1; ring))

#print axioms zoom_mul
#print axioms change
end Face
end Folk
