module CategoricalEcologyAdaptiveManagementExt

using CategoricalEcology
using CategoricalEcology: BeliefCoalgebra
import AdaptiveManagement as AM

function _as_belief_coalgebra_impl(m::AM.EcologicalMDP; name::Symbol = :mdp_coalgebra)
    return BeliefCoalgebra(m, :mdp, name)
end

function _as_belief_coalgebra_impl(m::AM.EcologicalPOMDP; name::Symbol = :pomdp_coalgebra)
    return BeliefCoalgebra(m, :pomdp, name)
end

function _bellman_lens_impl(bc::BeliefCoalgebra)
    if bc.kind === :mdp
        mdp = bc.model::AM.EcologicalMDP
        return (
            forward = (b, a) -> AM.transition_matrix(mdp, a) * b,
            backward = V -> AM.bellman_backup(mdp, V),
            backup = V -> AM.bellman_backup(mdp, V),
            discount = mdp.discount,
        )
    elseif bc.kind === :pomdp
        pomdp = bc.model::AM.EcologicalPOMDP
        return (
            forward = (b, a, o) -> AM.belief_update(pomdp, b, a, o),
            backward = V -> AM.bellman_backup(pomdp.mdp, V),
            backup = V -> AM.bellman_backup(pomdp.mdp, V),
            discount = pomdp.mdp.discount,
        )
    end
    throw(ArgumentError("unsupported BeliefCoalgebra kind :$(bc.kind)"))
end

end # module CategoricalEcologyAdaptiveManagementExt
