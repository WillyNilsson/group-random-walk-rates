import RatioRank
import BlockCoding
import OrderedProducts
import SortedResidual

-- Show the exact counting conventions, statement and dependencies.
#print OrderedProducts.products
#print OrderedProducts.paths
#print OrderedProducts.signed
#print OrderedProducts.short
#check OrderedProducts.full_statement

#print axioms OrderedProducts.row
#print axioms OrderedProducts.reverse_overlap
#print axioms OrderedProducts.pair_gain
#print axioms OrderedProducts.block
#print axioms OrderedProducts.select_sign
#print axioms OrderedProducts.visits_cons
#print axioms OrderedProducts.visits_pos
#print axioms OrderedProducts.reach
#print axioms OrderedProducts.ordered_products
#print axioms OrderedProducts.credit_lb
#print axioms OrderedProducts.signed_choice_bound
#print axioms OrderedProducts.loss_mul
#print axioms OrderedProducts.loss_word
#print axioms OrderedProducts.card_box
#print axioms OrderedProducts.overlap_box
#print axioms OrderedProducts.lift_loss
#print axioms OrderedProducts.folner_digits
#print axioms OrderedProducts.count_products
#print axioms OrderedProducts.ordered_folner
#print axioms OrderedProducts.full_statement


#print WeightedCollection.Alphabet
#print WeightedCollection.count
#check WeightedCollection.full_statement
#print LeadingBrackets.Data
#print LeadingBrackets.Tree
#print LeadingBrackets.budget
#print LeadingBrackets.choices
#print LeadingBrackets.pairs
#check LeadingBrackets.expansion
#print LeadingBrackets.Regime
#print LeadingBrackets.Regime.Good
#print LeadingBrackets.Regime.cost
#print LeadingBrackets.Regime.valid
#print LeadingBrackets.Regime.words
#print LeadingBrackets.Regime.mainPart
#check LeadingBrackets.Regime.full_statement
#print axioms WeightedCollection.ev_nil
#print axioms WeightedCollection.ev_cons
#print axioms WeightedCollection.ev_append
#print axioms WeightedCollection.mass_nil
#print axioms WeightedCollection.mass_cons
#print axioms WeightedCollection.mass_append
#print axioms WeightedCollection.charge_nn
#print axioms WeightedCollection.mass_nn
#print axioms WeightedCollection.charge_cross
#print axioms WeightedCollection.charge_scale
#print axioms WeightedCollection.mass_scale
#print axioms WeightedCollection.move
#print axioms WeightedCollection.extract
#print axioms WeightedCollection.charge_base
#print axioms WeightedCollection.monotone_base
#print axioms WeightedCollection.base_estimate
#print axioms WeightedCollection.sort_aux
#print axioms WeightedCollection.mass_count
#print axioms WeightedCollection.full_statement
#print axioms LeadingBrackets.ev_nil
#print axioms LeadingBrackets.ev_cons
#print axioms LeadingBrackets.ev_append
#print axioms LeadingBrackets.heavy_nil
#print axioms LeadingBrackets.heavy_cons
#print axioms LeadingBrackets.heavy_append
#print axioms LeadingBrackets.lead_nil
#print axioms LeadingBrackets.lead_append
#print axioms LeadingBrackets.pow_step
#print axioms LeadingBrackets.conjugate_one
#print axioms LeadingBrackets.conjugate_term
#print axioms LeadingBrackets.conj_list
#print axioms LeadingBrackets.single
#print axioms LeadingBrackets.pairs_cons
#print axioms LeadingBrackets.bracket_aux
#print axioms LeadingBrackets.full_statement
#print axioms LeadingBrackets.expansion
#print axioms LeadingBrackets.commute_retained
#print axioms LeadingBrackets.peel
#print axioms LeadingBrackets.residual
#print axioms LeadingBrackets.Regime.wrap
#print axioms LeadingBrackets.Regime.wrap_signed
#print axioms LeadingBrackets.Regime.isCentral
#print axioms LeadingBrackets.Regime.before_sorting
#print axioms LeadingBrackets.Regime.full_statement

#print BlockCoding.Code
#print BlockCoding.correction
#check BlockCoding.reassemble
#print axioms BlockCoding.reassemble
#check BlockCoding.same_record
#print axioms BlockCoding.same_record
#check BlockCoding.endpoint_bound
#print axioms BlockCoding.endpoint_bound
#check BlockCoding.fibre_bound
#print axioms BlockCoding.fibre_bound
#check BlockCoding.concatenate
#print axioms BlockCoding.concatenate
#check BlockCoding.one_more
#print axioms BlockCoding.one_more
#check BlockCoding.upper_corner
#print axioms BlockCoding.upper_corner
#check BlockCoding.counter_image
#print axioms BlockCoding.counter_image
#check BlockCoding.log_cost
#print axioms BlockCoding.log_cost

#check RatioRank.same_ker
#print axioms RatioRank.same_ker
#check RatioRank.one_more
#print axioms RatioRank.one_more
#check RatioRank.general_count
#print axioms RatioRank.general_count
#check RatioRank.pair_bound
#print axioms RatioRank.pair_bound
#check RatioRank.full_statement
#print axioms RatioRank.full_statement
#check RatioRank.projection
#print axioms RatioRank.projection
