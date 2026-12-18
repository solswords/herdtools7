func f(i: integer) => integer
begin
    return i;
end;

func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    let x = UInt(read_memory{8}(addr));
    let y = f(x);
    write_memory{8}(addr, y[0+:8]);
    return 0;
end;
