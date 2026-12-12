import Mathlib
namespace ProductPauliDensity
open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Local := Fin 3 × Bool
abbrev Probe (n : ℕ) := Fin n → Local
abbrev Mat (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- Z, X, Y in this order. The sign true selects the positive eigenstate. -/
noncomputable def localDensity (r : Local) (i j : Bool) : ℂ :=
  let s : ℂ := if r.2 then 1 else -1
  match r.1.1 with
  | 0 => if i = j ∧ i = !r.2 then 1 else 0
  | 1 => if i = j then 1/2 else s/2
  | _ => if i = j then 1/2 else if i then s*Complex.I/2 else -(s*Complex.I)/2

noncomputable def input {n : ℕ} (u : Probe n) : Mat n :=
  Matrix.of fun i j => ∏ k, localDensity (u k) (i k) (j k)

end ProductPauliDensity
