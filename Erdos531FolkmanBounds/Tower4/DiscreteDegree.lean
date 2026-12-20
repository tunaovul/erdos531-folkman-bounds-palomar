module

public import Erdos531FolkmanBounds.Tower4.LengthCheck

/-! REPORT7 §5.1 lines 235–239. A difference-based definition of
polynomial phases. The coefficient is the full top difference. -/

@[expose] public section

namespace Folk

def delta (f : ℤ → Tor) (h x : ℤ) := f (x+h) - f x

def TopDiff : ℕ → (ℤ → Tor) → Tor → Prop
  | 0, f, a => ∀ x, f x = a
  | d+1, f, a => ∀ h, TopDiff d (delta f h) (h • a)

variable {d : ℕ} {f g : ℤ → Tor} {a b : Tor}

theorem TopDiff.add (h : TopDiff d f a) (k : TopDiff d g b) :
    TopDiff d (fun x => f x + g x) (a+b) := by
  induction d generalizing a b f g with
  | zero =>
    rw [TopDiff] at *
    exact fun x => by rw [h,k]
  | succ d ih =>
    rw [TopDiff] at *
    intro t
    rw [show delta (fun x => f x + g x) t = fun x => delta f t x + delta g t x by
      funext x; dsimp only [delta]; abel,smul_add]
    exact ih (h t) (k t)

theorem TopDiff.shift (h : TopDiff d f a) (t : ℤ) :
    TopDiff d (fun x => f (x+t)) a := by
  induction d generalizing a f with
  | zero =>
    rw [TopDiff] at *
    exact fun x => h _
  | succ d ih =>
    rw [TopDiff] at *
    intro j
    rw [show delta (fun x => f (x+t)) j = fun x => delta f j (x+t) by
      funext x; dsimp only [delta]; rw [add_right_comm]]
    exact ih (h j)

theorem TopDiff.scale (h : TopDiff d f a) (t : ℤ) :
    TopDiff d (fun x => t • f x) (t • a) := by
  induction d generalizing a f with
  | zero =>
    rw [TopDiff] at *
    exact fun x => by rw [h]
  | succ d ih =>
    rw [TopDiff] at *
    intro j
    rw [show delta (fun x => t • f x) j = fun x => t • delta f j x by
      funext x; dsimp only [delta]; rw [smul_sub],smul_comm j t]
    exact ih (h j)

theorem TopDiff.raise (h : TopDiff d f a) :
    TopDiff (d+1) (fun x => x • f x) ((d+1) • a) := by
  induction d generalizing a f with
  | zero =>
    rw [TopDiff] at h
    rw [TopDiff]
    intro j
    rw [TopDiff]
    intro x
    simp [delta,h,add_smul]
  | succ d ih =>
    rw [TopDiff]
    intro j
    have g := ((h.shift j).scale j)
    rw [TopDiff] at h
    have u := (ih (h j)).add g
    rw [show delta (fun x => x • f x) j =
        fun x => x • delta f j x + j • f (x+j) by
          funext x; dsimp only [delta]; rw [add_smul,smul_sub]; abel,
      smul_comm j (d+1+1),succ_nsmul]
    exact u

theorem monomial (d : ℕ) (a : Tor) :
    TopDiff d (fun x => x^d • a) (d.factorial • a) := by
  induction d with
  | zero => simp [TopDiff]
  | succ d ih =>
    have h := ih.raise
    simp only [Nat.factorial_succ,mul_smul,pow_succ']
    exact h

theorem TopDiff.linear {f : ℤ → Tor} (h : TopDiff 1 f a) (x : ℤ) :
    f x = x • a + f 0 := by
  rw [TopDiff] at h
  have t := h x
  rw [TopDiff] at t
  simpa [delta] using sub_eq_iff_eq_add.mp (t 0)
#print axioms monomial
end Folk
