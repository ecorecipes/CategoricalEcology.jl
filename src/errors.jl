"""
    CategoricalEcologyError <: Exception

Abstract root exception type for `CategoricalEcology.jl`.
"""
abstract type CategoricalEcologyError <: Exception end

"""
    MissingEcologyExtensionError <: CategoricalEcologyError

Thrown when a unified categorical lifter in `CategoricalEcology.jl` is called for a
domain package whose weak-dependency extension has not yet been loaded.
"""
struct MissingEcologyExtensionError <: CategoricalEcologyError
    method::Symbol
    package::Symbol
end

function Base.showerror(io::IO, e::MissingEcologyExtensionError)
    return print(
        io, "MissingEcologyExtensionError: `", e.method,
        "` requires loading `using ", e.package, "` first."
    )
end

"""
    CospanInterfaceError <: CategoricalEcologyError

Thrown when two open ecological cospans have incompatible boundary ports for sequential
composition or UWD `oapply`.
"""
struct CospanInterfaceError <: CategoricalEcologyError
    operation::Symbol
    detail::String
end

function Base.showerror(io::IO, e::CospanInterfaceError)
    return print(io, "CospanInterfaceError in `", e.operation, "`: ", e.detail)
end

"""
    CertificateValidationError <: CategoricalEcologyError

Thrown when an exact rational certificate fails pre-export algebraic verification.
"""
struct CertificateValidationError <: CategoricalEcologyError
    schema::String
    detail::String
end

function Base.showerror(io::IO, e::CertificateValidationError)
    return print(io, "CertificateValidationError (", e.schema, "): ", e.detail)
end

function _require_ext(ext_name::Symbol, method::Symbol, pkg::Symbol)
    ext = Base.get_extension(CategoricalEcology, ext_name)
    ext === nothing && throw(MissingEcologyExtensionError(method, pkg))
    return ext
end
