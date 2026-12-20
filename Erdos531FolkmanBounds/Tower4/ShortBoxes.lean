module

public import Erdos531FolkmanBounds.Tower4.Endpoints

/-! REPORT7 §6 lines 294–300. Shift the base by the second endpoint. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {P n : ℕ} [NeZero P]

def translateCorners (f : ZMod P → ℝ) (q a b : ℕ) (z : ZMod P) :=
  f (z+(q:ZMod P)*a) * f (z+(q:ZMod P)*b)

def progressionSeq (f : ZMod P → ℝ) (q : ℕ) (z : ZMod P) : SeqR :=
  fun j => f (z+(q:ZMod P)*j)

omit [NeZero P] in
theorem vertices_corners (f : ZMod P → ℝ) (q a b : ℕ) (z : ZMod P) (h : Dirs n P) :
    vertices (translateCorners f q a b) h z =
      vertices f h (z+(q:ZMod P)*a) * vertices f h (z+(q:ZMod P)*b) := by
  unfold vertices
  simp only [translateCorners,prod_mul_distrib,add_right_comm z _ ((q:ZMod P)*a),
    add_right_comm z _ ((q:ZMod P)*b)]

omit [NeZero P] in
theorem seq_corners (f : ZMod P → ℝ) (q a b : ℕ) (z : ZMod P) :
    progressionSeq (translateCorners f q a b) q z = corners (progressionSeq f q z) a b := by
  funext j
  simp only [progressionSeq,translateCorners,corners,Nat.cast_add,mul_add]
  rw [add_right_comm z _ ((q:ZMod P)*a),add_right_comm z _ ((q:ZMod P)*b),add_assoc,add_assoc]

theorem face_corners (f : ZMod P → ℝ) (q a b : ℕ) (h : Dirs n P) :
    faceMean f (Fin.cons ((q:ZMod P)*((a:ZMod P)-b)) h) =
      faceMean (translateCorners f q a b) h := by
  unfold faceMean
  rw [← cyc_shift _ ((q:ZMod P)*(b:ZMod P))]
  apply congrArg cycMean
  funext z
  rw [vertices_succ,vertices_corners]
  simp only [Fin.cons_succ,Fin.cons_zero]
  rw [add_comm ((q:ZMod P)*b) z,
    show z+(q:ZMod P)*b+(q:ZMod P)*((a:ZMod P)-b) = z+(q:ZMod P)*a by ring,mul_comm]

theorem short_succ (f : ZMod P → ℝ) (n q M : ℕ) :
    shortCube f (n+1) q M = avg (range M) fun a =>
      avg (range M) fun b => shortCube (translateCorners f q a b) n q M := by
  unfold shortCube
  rw [vec_join,triangle_endpoints]
  apply congrArg (avg _)
  funext a
  apply congrArg (avg _)
  funext b
  apply congrArg (vecAv M)
  funext y
  have e : (fun i => (q:ZMod P) * (join ((a:ℤ)-b) y i : ZMod P)) =
      Fin.cons (α := fun _ => ZMod P) ((q:ZMod P)*((a:ZMod P)-b))
        (fun i => (q:ZMod P)*(y i:ZMod P)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [e,face_corners]

theorem short_boxes (f : ZMod P → ℝ) (n q M : ℕ) :
    shortCube f n q M = cycMean fun z => boxMean M n (progressionSeq f q z) := by
  induction n generalizing f with
  | zero =>
    rw [shortCube,vec_zero,faceMean,vertices_zero]
    simp only [boxMean_zero,progressionSeq,Nat.cast_zero,mul_zero,add_zero]
  | succ n ih =>
    rw [short_succ]
    simp only [ih,cyc_eq,seq_corners,boxMean_succ]
    rw [show (avg (range M) fun a => avg (range M) fun b => avg univ fun z =>
        boxMean M n (corners (progressionSeq f q z) a b)) =
        avg (range M) fun a => avg univ fun z => avg (range M) fun b =>
          boxMean M n (corners (progressionSeq f q z) a b) by
            apply congrArg (avg _)
            funext a
            rw [avg_swap]]
    rw [avg_swap]

#print axioms short_boxes
end Folk
