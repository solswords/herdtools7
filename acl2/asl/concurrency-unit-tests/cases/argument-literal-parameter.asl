func width{N}(a: bits(N)) => integer
begin
    return N;
end;

func main() => integer
begin
    let x = '001';
    return width{3}(x);
end;
