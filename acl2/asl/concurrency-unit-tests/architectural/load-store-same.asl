var _SP_EL0: bits(64) = '0000000000000000000000000000000000000000000000000000000000001000';
var _PC: bits(64) = '0000000000000000000000000000000000000000000000000000000000000011';

func main() => integer
begin
    let a = _SP_EL0;
    let x = read_memory{64}(a);
    write_memory{64}(a, x);
    _PC = x;
    return 0;
end;
