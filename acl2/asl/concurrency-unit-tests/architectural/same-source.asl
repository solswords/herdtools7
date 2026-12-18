var _SP_EL0: bits(64) = '0000000000000000000000000000000000000000000000000000000000001000';

func main() => integer
begin
    let x = _SP_EL0;
    write_memory{64}(x, x);
    return 0;
end;
