module

public import Erdos531FolkmanBounds.Tower3.AlignCluster

/-! Identify the difference of two iid sums with the signed configuration
count. The offset determines the last horizontal variable. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {N n : ℕ}

theorem iid_tuple (M : Law Vertex) (n : ℕ) (f : Vertex → ℝ) :
    (iid M n).ev f =
      ∑ z ∈ tuples M n, (∏ i, M.wt (z i)) * f (∑ i, z i) := by
  induction n generalizing f with
  | zero =>
    have h : tuples M 0 = {fun _ => 0} := by
      ext z
      rw [tuples,Fintype.mem_piFinset,mem_singleton]
      exact iff_of_true (fun j => Fin.elim0 j) (Subsingleton.elim _ _)
    simp [iid_zero,h]
  | succ n ih =>
    rw [iid_succ]
    change _ = ∑ z ∈ cart M.supp (n+1), (∏ i, M.wt (z i)) * f (∑ i, z i)
    rw [cart_join]
    unfold Law.ev
    apply sum_congr rfl
    intro v _
    change M.wt v * (iid M n).ev (fun x => f (v+x)) = _
    rw [ih]
    simp only [tuples,cart,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,mul_sum,mul_assoc]

theorem tuples_add (M : Law Vertex) (f : (Fin (n+n) → Vertex) → ℝ) :
    (∑ z ∈ tuples M (n+n), f z) =
      ∑ u ∈ tuples M n, ∑ v ∈ tuples M n, f (Fin.append u v) := by
  let g (p : (Fin n → Vertex) × (Fin n → Vertex)) := Fin.append p.1 p.2
  have inj : Function.Injective g := by
    intro u v e
    exact Prod.ext (funext fun i => by simpa [g] using congrFun e (Fin.castAdd n i))
      (funext fun i => by simpa only [g,Fin.append_right] using congrFun e (Fin.natAdd n i))
  have eq : tuples M (n+n) = (tuples M n ×ˢ tuples M n).image g := by
    ext z
    simp only [tuples,Fintype.mem_piFinset,mem_image,mem_product]
    constructor
    · intro h
      exact ⟨(fun i => z (Fin.castAdd n i),fun i => z (Fin.natAdd n i)),
        ⟨fun i => h _,fun i => h _⟩,Fin.append_castAdd_natAdd⟩
    rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ i
    cases i using Fin.addCases with
    | left i => simpa only [g,Fin.append_left] using ha i
    | right i => simpa only [g,Fin.append_right] using hb i
  rw [eq,sum_image inj.injOn,sum_product]

theorem signed_append (a b : Fin n → Vertex) :
    signedSum (Fin.append a b) = (∑ i, a i) - ∑ i, b i := by
  have l (i : Fin n) : sign (n+n) (Fin.castAdd n i) = 1 := by
    simp only [sign,Fin.val_castAdd]
    split <;> omega
  have r (i : Fin n) : sign (n+n) (Fin.natAdd n i) = -1 := by
    simp only [sign,Fin.val_natAdd]
    split <;> omega
  rw [signedSum,Fin.sum_univ_add]
  simp only [l,r,Fin.append_left,Fin.append_right,one_smul,neg_one_smul,sum_neg_distrib,
    sub_eq_add_neg]

theorem signed_config (M : Law Vertex) (n : ℕ) (p : Vertex → Prop) :
    (differences (iid M n)).mass p = config M (n+n) p := by
  rw [← flag_mass,differences_ev,iid_tuple,config,tuples_add]
  apply sum_congr rfl
  intro a _
  rw [iid_tuple,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [signed_append,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,flag,mul_ite,mul_one,mul_zero]

theorem graph_encode (W : Plane) (hn : 0 < N) (hn' : 0 < n) {b : ℤ}
    {z : Fin (n+1) → Vertex} (h : (signedSum z).1 = b)
    (mem : z ∈ tuples (graph W hn) (n+1)) :
    encode z ∈ (samples W hn n b).supp ∧
      N * (∏ i, (graph W hn).wt (z i)) ≤ (samples W hn n b).wt (encode z) := by
  have t (i) := graph_mem.mp (show z i ∈ graphSet W N from Fintype.mem_piFinset.mp mem i)
  refine ⟨mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (t i.castSucc).1),?_⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    rw [recover hn' h]
    exact (t i).2
  let m i := (W.μ (z i).1).wt (z i).2
  have last : (N:ℝ)*D N (z (Fin.last n)).1 ≤ 1 := by
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    simpa [hN.ne'] using mul_le_mul_of_nonneg_left (D_le hn (z (Fin.last n)).1) hN.le
  have eq : ywt W b (encode z).1 (encode z).2 = ∏ i, m i := by
    apply prod_congr rfl
    intro i _
    rw [recover hn' h]
    rfl
  change (N:ℝ) * (∏ i, D N (z i).1 * m i) ≤ xwt N (encode z).1 * ywt W b (encode z).1 (encode z).2
  rw [prod_mul_distrib,eq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => (W.μ _).nn _ (t i).2)
  rw [Fin.prod_univ_castSucc,mul_left_comm]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => D_nn _ _) last

theorem graph_block (W : Plane) (hn : 0 < N) (hn' : 0 < n) (b : ℤ) (p : Tor → Prop) :
    N * config (graph W hn) (n+1) (fun z => z.1 = b ∧ p z.2) ≤
      (blockLaw W hn n b).mass p := by
  let U := live (m := n+1) (graph W hn) (fun z => z.1 = b ∧ p z.2)
  let μ := samples W hn n b
  have good {z} (h : z ∈ U) : (signedSum z).1 = b := (mem_live h).2.1.1
  have inj : Set.InjOn encode (U : Set (Fin (n+1) → Vertex)) := by
    intro z hz w hw e
    funext i
    exact Prod.ext (by rw [← recover hn' (good hz),← recover hn' (good hw),e])
      (congrArg (fun s : Sample n => s.2 i) e)
  rw [config_live,blockLaw,Law.push_mass,Law.mass_eq,mul_sum]
  apply le_trans (b := ∑ z ∈ U, μ.wt (encode z))
  · exact sum_le_sum fun z hz => (graph_encode W hn hn' (good hz) (mem_live hz).1).2
  rw [← sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun s hs _ => μ.nn s (mem_filter.mp hs).1)
  intro s hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  exact mem_filter.mpr ⟨(graph_encode W hn hn' (good hz) (mem_live hz).1).1,
    by rw [freq_encode]; exact (mem_live hz).2.1.2⟩

#print axioms iid_tuple
#print axioms tuples_add
#print axioms signed_append
#print axioms signed_config
#print axioms graph_encode
#print axioms graph_block
end Folk.Align
