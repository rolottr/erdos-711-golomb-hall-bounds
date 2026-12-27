/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Vendored Upstream Definitions for Erdős Problem 711

Verbatim copy of `HasDivisibleDistinctTuple` and `IsMinimalIntervalLength` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/711.lean`,
pinned commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`), placed under namespace
`Upstream.Erdos711` for kernel-checked statement fidelity without requiring the
`FormalConjecturesUtil` macro package.
-/

namespace Upstream.Erdos711

/-- There are distinct $a_1,\ldots,a_n$ in the open interval $(m,m+L)$ such that
$i \mid a_i$ for every $1 \leq i \leq n$. -/
def HasDivisibleDistinctTuple (n m L : Nat) : Prop :=
  ∃ a : Fin n → Nat,
    Function.Injective a ∧
      ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

/-- $L$ is the minimal interval length for the parameters $(n,m)$. -/
def IsMinimalIntervalLength (n m L : Nat) : Prop :=
  HasDivisibleDistinctTuple n m L ∧
    ∀ L', HasDivisibleDistinctTuple n m L' → L ≤ L'

end Upstream.Erdos711
