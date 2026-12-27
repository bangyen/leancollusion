#!/usr/bin/env bash
# Fail if a main theorem depends on sorryAx or on any axiom outside Lean's standard
# three: propext, Classical.choice, Quot.sound.
#
# Usage: ./tools/check_axioms.sh
# Requires: `lake build` to have run first (uses the built olean files).
set -euo pipefail

cd "$(dirname "$0")/.."

THEOREMS="
isNash_firstOrder
cournotNash_iff
monopoly_optimal
monopoly_gap
price_gap_eq
price_gap_pos
screen_nash_zero
screen_monopoly_one
nashProfit_eq
collusiveProfit_eq
deviation_gap
payoff_ordering
incentiveConstraint_iff
criticalDiscount_eq
grimTrigger_sustainability
averagePayoff_le
averagePayoff_eq
tendsto_averagePayoff
value_grimTrigger
grimTrigger_isSubgamePerfect
constraint_of_isSubgamePerfect
payoff_le
tendsto_value
collusion_isSubgamePerfect_iff
uniform_isSubgamePerfect_iff
leastQuantity_lt
exists_profitable_collusion
uniform_isSubgamePerfect_iff_screen
one_le_maxScreen_iff
value_stickAndCarrot
stickAndCarrot_isSubgamePerfect
leastDiscount_le_of_isRepeatedNash
exists_isSubgamePerfect
collusion_sustainable_iff
leastDiscount_lt_criticalDiscount
constraint_of_stickAndCarrot
mirror_isSubgamePerfect
stickDiscount_le_of_isSubgamePerfect
stick_sustainable_iff
stickDiscount_lt_criticalDiscount
oneShot_le_value
exists_stick_of_isStronglySymmetric
symmetric_sustainable_iff
averagePayoff_succ
averagePayoff_eq_of_recursion
play_simpleStrategy
value_simpleStrategy
simpleStrategy_isSubgamePerfect
path_isSubgamePerfect
twoPeriod_sustainable
targeted_sustainable
targetedDiscount_lt_stickDiscount
targeted_beats_symmetric
collusion_sustainable_iff_of_five_le
security_bound
leastQuantityAny_le
screen_le_screenCap
one_le_screenCap_iff
leastQuantityAny_isSubgamePerfect
sum_value_le
leastQuantityAny_le_totalOutput
screen_le_screenCap_every
screen_lt_one_every
leastDiscount_lt_of_lt
criticalDiscount_lt_of_lt
screenCap_lt_of_lt
screenCap_le
monopoly_output_iff
estimatedScreen_eq
estimatedScreen_nash
estimatedScreen_le_every
unequal_unique
unequal_isNash_iff
unequal_screen_nash
bertrand_grimTrigger
bertrand_sustainable_iff
grimTrigger_isRepeatedNash
collusion_isRepeatedNash_iff
finite_isSubgamePerfect_iff
finite_cournot
two_firms_bound
three_firms_bound
four_firms_bound
limit_attained_iff
sustainable_iff
delayedTrigger_isRepeatedNash
constraint_of_delayedTrigger
slow_detection_iff
lottery_isNash_iff
noisy_iff
noisy_collusion_iff
leastDiscount_le_of_isRandomNash
random_collusion_iff
exists_punishmentPath
tendsto_horizonValue
temporary_iff
price_war_iff
temporaryValue_antitone
two_firms_longer_punishment
"

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
{
  echo "import Leancollusion"
  for thm in $THEOREMS; do echo "#print axioms Leancollusion.$thm"; done
} > "$tmpdir/axioms.lean"

out="$(lake env lean "$tmpdir/axioms.lean")" || { echo "$out"; echo "FAIL: could not check the axioms"; exit 1; }
echo "$out"

# One report per theorem, so that none is skipped unnoticed.
want="$(echo $THEOREMS | wc -w | tr -d ' ')"
got="$(echo "$out" | grep -cE 'depends on axioms|does not depend on any axioms' || true)"
if [ "$want" != "$got" ]; then
  echo "FAIL: expected $want reports, got $got"
  exit 1
fi

# Lean may wrap a long list, so join the lines first.
axioms="$(echo "$out" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' | sort -u)"
extra=""
for ax in $axioms; do
  case "$ax" in
    propext | Classical.choice | Quot.sound) ;;
    *) extra="$extra $ax" ;;
  esac
done
if [ -n "$extra" ]; then
  echo "FAIL: unexpected axioms:$extra"
  exit 1
fi

echo "OK: all $want theorems depend only on the standard axioms."
