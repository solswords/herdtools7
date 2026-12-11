func convert{N}(v: bits(N)) => integer
begin
    return UInt(v);
end;

func main() => integer
begin
    return convert{3}('101');
end;
