module

public import Erdos531FolkmanBounds.Tower4.LocalLength

/-! REPORT7 §6 lines 292–309. Choose the local grid and supply all
inputs for the recursive partition. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {k i n H X M Z q : ℕ} {f : ℕ → ℝ}

def winLen (k n M : ℕ) := if n = 1 then M else 2*k*M

theorem len_le (hk : 2 ≤ k) (n M : ℕ) :
    M ≤ winLen k n M ∧ winLen k n M ≤ 2*k*M := by
  have t : M ≤ 2*k*M := Nat.le_mul_of_pos_left _ (by omega)
  unfold winLen
  split <;> exact ⟨by first | exact t | exact le_rfl, by first | exact t | exact le_rfl⟩

theorem width_le (hk : 2 ≤ k) (nk : n+1 ≤ k) (hm : 0 < M) :
    1+n*(M-1) ≤ winLen k n M := by
  unfold winLen
  split
  · next h => rw [h,one_mul]; omega
  have t := Nat.mul_le_mul nk (Nat.sub_le M 1)
  nlinarith

structure LocalGrid (k i n H X q M Z : ℕ) (f : ℕ → ℝ) : Prop where
  qp : 0 < q
  mp : 0 < M
  width : 1+n*(M-1) ≤ Z
  length : Z = winLen k n M
  room : Room k X (i+1) n Z
  boundary : 2*(q:ℝ)*Z ≤ allowance k * H
  many : u k i * H / 6 ≤ (goodStarts f q H Z M n (u k i)).card

theorem local_grid (hk : 2 ≤ k) (hn : 1 ≤ n) (a : i+(n+1) = k)
    (r : Room k X i (n+1) H)
    (hf : ∀ j, |f j| ≤ 1) (supp : ∀ j, j ∉ Icc 1 H → f j = 0)
    (big : u k i ≤ U (n+1) (8*k*H) f) :
    ∃ q M Z, LocalGrid k i n H X q M Z f := by
  have hh := r.pos
  have m : H ≤ 8*k*H := Nat.le_mul_of_pos_left _ (by omega)
  have hp : NeZero (8*k*H) := ⟨by positivity⟩
  rw [U_eq] at big
  have ik : i ≤ k := by omega
  have nk : n+1 ≤ k := by omega
  obtain ⟨q,M,hq,hm,size,fit,good⟩ := short_from_flat hk hn (by omega : n ≤ k)
    (liftC (8*k*H) f) (fun _ => hf _) (localTol_pos hk) (localTol_small hk) (tol_for_flat hk ik)
    (u_pos hk i) (u_unit hk i) (cost_ready hk nk r.size m) big
  obtain ⟨b,c⟩ := len_le hk n M
  obtain ⟨edge,lost⟩ := boundary_cost hk ik fit c
  have width := width_le hk nk hm
  exact ⟨q,M,winLen k n M,hq,hm,width,rfl,r.step (child_length hk nk m b hm size),lost,
    good_many hf supp (u_pos hk i) hq width m edge good⟩

theorem LocalGrid.good (g : LocalGrid k i n H X q M Z f) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (nk : n ≤ k) {y : ℕ} (hy : y ∈ goodStarts f q H Z M n (u k i)) :
    u k (i+1) ≤ U n (8*k*Z) (windowFn f q y Z) := by
  have hz := g.room.pos
  have m : Z < 8*k*Z := by nlinarith
  have t := (mem_filter.mp hy).2.trans (restrict_window f q y g.mp hn g.width m)
  have a : Z = 2*k*M := by rw [g.length,winLen,ite_eq_right (by omega)]
  have p := g.mp
  have eq : (↑(8*k*Z:ℕ):ℝ)/M = 16*(k:ℝ)^2 := by
    rw [div_eq_iff (by positivity),a]
    push_cast
    ring
  rw [eq] at t
  exact u_transfer hk nk t
#print axioms local_grid
#print axioms LocalGrid.good
end Folk
