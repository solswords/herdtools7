var _SP_EL0: bits(64) = '0000000000000000000000000000000000000000000000000000000000001000';
var _PC: bits(64) = '0000000000000000000000000000000000000000000000000000000000000011';

func main() => integer
begin
    let address = _SP_EL0;
    let data = _PC;
    write_memory{64}(address, data);
    return 0;
end;
