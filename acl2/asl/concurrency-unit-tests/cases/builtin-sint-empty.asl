func signed_value{N}(x: bits(N)) => integer
begin
    return SInt(x);
end;

func main() => integer
begin
    return signed_value{0}('');
end;
